#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 19 (`verifier_stage19.ode`).

Stage 19 (`v_verify_selfhost19_elf64`) composes Stages 8, 14, 16, 17, and 18 by
BLAKE3 digest and adds two major real-world capabilities across BOTH x86-64 and
AArch64 ELF64 binaries:
  1. Writable output buffers with byte and 32-bit little-endian stores
     (`OP_STRB_MEM = 26`, `OP_STR_U32_MEM = 27`), pinned to Bob's
     `ExpectedContract` (`brw` in `{0, 1}`), requiring in-trace store address,
     Farkas `[addr, addr + width) <= [base, base + len)` bounds, no trace
     laundering (`bp == 1 => pub[val] == 1`), and sound `OP_CALL` writable
     permission + pairwise disjointness propagation (`v_call_bufs_rw19`).
  2. Constant-time branchless conditional select (`OP_CSEL = 28`: AArch64
     `csel xD, xN, xM, cond`, x86-64 `cmovCC r64, r64`) working even on
     kept-out-of-trace flags (`flag_pub == 0`), with 4 Farkas certificates
     proving `lo_row <= r_true, r_false <= hi_row`, fresh lane allocation, and
     sound trace propagation (`pub[dst] = fp & pub[r_true] & pub[r_false]`).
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
    _build_call16_cert, _build_place16_cert,
    _compile_multi_elf, _m,
)
from test_verifier_stage16 import (
    IS_LINUX_X86, IS_MAC_ARM, EXPECT16_MAGIC,
    OP_LDRB_MEM, OP_AND_REG, OP_AND_IMM, OP_SHR_IMM, OP_LEA_ADD,
    pack_stage16_proof_container,
    _pub_set_bit, _cert_le_const, _cert_ge_const, _cert_ldrb_bounds,
    _buf_pre_facts, _patch_u32,
)
from test_verifier_stage17 import (
    OP_LDR_U32_MEM, TBUF16_MAGIC,
    _entry_reg_valid, _x86_reg_idx, _cert_ldr32_bounds,
    _build_call_bufs17_cert, _build_call_range_cert,
)
from test_verifier_stage18 import (
    OP_SHL_IMM, MINI_VERIFIER_SRC,
    _decode_arm64_fn_s18, _x86_ilen18, _decode_x86_fn_s18,
    _r_scale, _build_mini_verifier_subject, _run_mini_verifier_native_oracle,
)

STAGE19_SRC = os.path.join(VER, "verifier_stage19.ode")
CT_WRITE_SRC = os.path.join(VER, "verifier_ct_write_subject.ode")
EXPECTED_STAGE19_CONTRACT = "3q3qj2zqsn5qkzzqgbnmtlnvedoj4pdl7jrt5g4t3d2bh5jzk42a"
EXPECTED_CT_WRITE_CONTRACT = "d5uxrdyzacofi27g7anxk2hss7s77ob3z5cobrdibtoznznzq5qa"

OP_STRB_MEM = 26
OP_STR_U32_MEM = 27
OP_CSEL = 28

_ARM64_CSEL_COND = {3: 0, 2: 1, 9: 2, 8: 3, 0: 4, 1: 5}
_X86_CMOV_COND = {0x42: 0, 0x43: 1, 0x46: 2, 0x47: 3, 0x44: 4, 0x45: 5}


def _norm_bufs19(bufs):
    """Normalize buffer descriptors to 4-tuples `(bl, ll, bp, brw)`."""
    return [b if len(b) == 4 else (b[0], b[1], b[2], 0) for b in bufs]


def build_expected_contract19(
    is_x86, sym_name, n_args, max_clob, init_pub_mask, ret_pub_req,
    bufs, use_range_want, want_lo, want_hi, want_row, pre_facts,
):
    """Encode Bob's independently supplied `ExpectedContract` manifest with `brw`."""
    nbufs = _norm_bufs19(bufs)
    assert len(nbufs) <= 4
    name_bytes = sym_name.encode("ascii")
    name_off = 96
    cur = (name_off + len(name_bytes) + 7) & ~7
    want_off = cur
    if not use_range_want:
        cur = want_off + 512
    pre_off = cur
    total = pre_off + len(pre_facts) * 512
    buf = bytearray(total)
    struct.pack_into(
        "<16I", buf, 0,
        EXPECT16_MAGIC, is_x86, n_args, max_clob,
        init_pub_mask, ret_pub_req, len(nbufs), 1 if use_range_want else 0,
        want_lo, want_hi, len(name_bytes), name_off,
        want_off, len(pre_facts), pre_off, 0,
    )
    for bi, (bl, ll, bp, brw) in enumerate(nbufs):
        struct.pack_into("<4H", buf, 64 + bi * 8, bl, ll, bp, brw)
    buf[name_off:name_off + len(name_bytes)] = name_bytes
    if not use_range_want:
        buf[want_off:want_off + 512] = _enc_row95(want_row)
    for i, pf in enumerate(pre_facts):
        buf[pre_off + i * 512:pre_off + (i + 1) * 512] = _enc_row95(pf)
    return bytes(buf)


def _decode_arm64_fn_s19(code, fn_off, rela_map, sym_to_fi):
    """Decode an AArch64 function body into Stage-19 (op, a, b, imm) records."""
    assert len(code) % 4 == 0
    insns = []
    n_calls = 0
    for wi in range(len(code) // 4):
        w = struct.unpack_from("<I", code, wi * 4)[0]
        if (w >> 10) == 933888:  # strb wS, [xAddr, #0]
            insns.extend([(OP_STRB_MEM, (w >> 5) & 31, w & 31, 0), (13, 0, 0, 0)])
        elif (w >> 10) == 3031040:  # str wS, [xAddr, #0]
            insns.extend([(OP_STR_U32_MEM, (w >> 5) & 31, w & 31, 0), (13, 0, 0, 0)])
        elif (w >> 21) == 1236 and ((w >> 10) & 3) == 0 and ((w >> 12) & 15) in _ARM64_CSEL_COND:
            rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
            c = _ARM64_CSEL_COND[(w >> 12) & 15]
            insns.extend([(OP_CSEL, rd, rn, rm * 16 + c), (13, 0, 0, 0)])
        else:
            one_ins, one_c = _decode_arm64_fn_s18(code[wi * 4:(wi + 1) * 4], fn_off + wi * 4, rela_map, sym_to_fi)
            for op, a, b, imm in one_ins:
                if op in (10, 11):
                    imm = 2 * wi + imm
                insns.append((op, a, b, imm))
            n_calls += one_c
    return insns, n_calls


def _x86_ilen19(code, pc):
    n = len(code)
    if pc >= n:
        return 0
    l18 = _x86_ilen18(code, pc)
    if l18 != 0:
        return l18
    b0 = code[pc]
    if b0 in (0x88, 0x89) and pc + 2 <= n:
        b1 = code[pc + 1]
        if b1 < 64 and (b1 & 7) not in (4, 5):
            if b0 == 0x89 or ((b1 >> 3) & 7) < 4:
                return 2
    if b0 in (0x40, 0x41, 0x44, 0x45) and pc + 3 <= n and code[pc + 1] in (0x88, 0x89):
        b2 = code[pc + 2]
        if b2 < 64 and (b2 & 7) not in (4, 5):
            return 3
    if b0 in (0x48, 0x49, 0x4C, 0x4D) and pc + 4 <= n and code[pc + 1] == 0x0F:
        if code[pc + 2] in _X86_CMOV_COND and code[pc + 3] >= 192:
            return 4
    return 0


def _decode_x86_fn_s19(code, fn_off, rela_map, sym_to_fi):
    """Decode an x86-64 function body into Stage-19 (op, a, b, imm) records."""
    pc = 0
    offs, lens = [], []
    while pc < len(code):
        l = _x86_ilen19(code, pc)
        assert 1 <= l <= len(code) - pc, f"x86 decode19 failed at pc={pc} l={l} bytes={code[pc:pc+8].hex()}"
        offs.append(pc)
        lens.append(l)
        pc += l
    off_to_idx = {o: i for i, o in enumerate(offs)}
    jcc8_map = {0x72: 0, 0x73: 1, 0x76: 2, 0x77: 3, 0x74: 4, 0x75: 5}
    jcc32_map = {0x82: 0, 0x83: 1, 0x86: 2, 0x87: 3, 0x84: 4, 0x85: 5}
    insns = []
    n_calls = 0
    for idx, (pc, l) in enumerate(zip(offs, lens)):
        b0 = code[pc]
        if l == 2 and b0 in (0x88, 0x89):
            b1 = code[pc + 1]
            addr = _x86_reg_idx(b1 & 7)
            val = _x86_reg_idx((b1 >> 3) & 7)
            insns.append((OP_STRB_MEM if b0 == 0x88 else OP_STR_U32_MEM, addr, val, 0))
        elif l == 3 and b0 in (0x40, 0x41, 0x44, 0x45) and code[pc + 1] in (0x88, 0x89):
            b1, b2 = code[pc + 1], code[pc + 2]
            addr = _x86_reg_idx(((b0 & 1) << 3) | (b2 & 7))
            val = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((b2 >> 3) & 7))
            insns.append((OP_STRB_MEM if b1 == 0x88 else OP_STR_U32_MEM, addr, val, 0))
        elif l == 4 and b0 in (0x48, 0x49, 0x4C, 0x4D) and code[pc + 1] == 0x0F and code[pc + 2] in _X86_CMOV_COND:
            b3 = code[pc + 3]
            dst = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((b3 >> 3) & 7))
            src = _x86_reg_idx(((b0 & 1) << 3) | (b3 & 7))
            c = _X86_CMOV_COND[code[pc + 2]]
            insns.append((OP_CSEL, dst, src, dst * 16 + c))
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
        else:
            one_ins, one_c = _decode_x86_fn_s18(code[pc:pc + l], fn_off + pc, rela_map, sym_to_fi)
            insns.extend(one_ins)
            n_calls += one_c
    return insns, n_calls


def _build_csel19_cert(facts, r_true, r_false, lo_row, hi_row, certs_buf, allow_dummy=False):
    """Build Stage-19 `OP_CSEL` certificate block `[lo_off, hi_off, c_tlo, c_flo, c_thi, c_fhi]`."""
    def mk(g):
        try:
            return _append_aligned(certs_buf, _build_farkas_cert(facts, g))
        except Exception:
            if not allow_dummy:
                raise
            return _append_aligned(certs_buf, struct.pack("<II", 0, 0) + _enc_row95(g))

    lo_off = _append_aligned(certs_buf, _enc_row95(lo_row))
    hi_off = _append_aligned(certs_buf, _enc_row95(hi_row))
    g_tlo = _r_sub(lo_row, r_true); g_tlo[0] -= 1
    g_flo = _r_sub(lo_row, r_false); g_flo[0] -= 1
    g_thi = _r_sub(r_true, hi_row); g_thi[0] -= 1
    g_fhi = _r_sub(r_false, hi_row); g_fhi[0] -= 1
    c_tlo = mk(g_tlo)
    c_flo = mk(g_flo)
    c_thi = mk(g_thi)
    c_fhi = mk(g_fhi)
    return _append_aligned(certs_buf, struct.pack("<6I", lo_off, hi_off, c_tlo, c_flo, c_thi, c_fhi))


def _build_fn_prog_states19(insns, fn_spec, all_specs, is_x86, certs_buf):
    """Build Stage-19 `(prog_bytes, states_bytes, tstates_list, meta)` for one function."""
    n_args = fn_spec["n_args"]
    pre_facts = fn_spec.get("pre_facts", [])
    want = fn_spec.get("want", [0] * 32)
    use_range = fn_spec.get("use_range_want", 0)
    wlo = fn_spec.get("want_lo", 0)
    whi = fn_spec.get("want_hi", 0)
    bufs = _norm_bufs19(fn_spec.get("bufs", []))
    bufs3 = [(bl, ll, bp) for (bl, ll, bp, _brw) in bufs]
    init_pub_mask = fn_spec["init_pub_mask"]
    places = fn_spec.get("places", {})
    ldrb_buf_idx = fn_spec.get("ldrb_buf_idx", {})
    ldr32_buf_idx = fn_spec.get("ldr32_buf_idx", {})
    strb_buf_idx = fn_spec.get("strb_buf_idx", {})
    str32_buf_idx = fn_spec.get("str32_buf_idx", {})
    csel_bounds = fn_spec.get("csel_bounds", {})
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
                nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, nrv, nfm, npm, 0, nv, fact_row=frow)
            else:
                nd["place_off"] = _build_call_range_cert(regs, facts, cspec, is_x86, certs_buf, allow_dummy_oob=allow_dummy_oob)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[0] = _r_var(v_new)
                nfacts = facts + [_r_ge(_r_var(v_new), _r_const(cspec["want_lo"])), _r_le(_r_var(v_new), _r_const(cspec["want_hi"]))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, nrv, nfm, npm, 0, v_new)
        elif op in (OP_LDRB_MEM, OP_LDR_U32_MEM):
            bi = ldrb_buf_idx[pc] if op == OP_LDRB_MEM else ldr32_buf_idx[pc]
            bl, ll, bp, _brw = bufs[bi]
            tstates[si][3] = bi
            c0, c1 = (_cert_ldrb_bounds if op == OP_LDRB_MEM else _cert_ldr32_bounds)(
                facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], certs_buf, allow_dummy_oob=allow_dummy_oob)
            hi_v = 255 if op == OP_LDRB_MEM else 4294967295
            nd["cert0"], nd["cert1"] = c0, c1
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi_v))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, bp), 0, v_new)
        elif op in (OP_STRB_MEM, OP_STR_U32_MEM):
            bi = strb_buf_idx[pc] if op == OP_STRB_MEM else str32_buf_idx[pc]
            bl, ll, _bp, _brw = bufs[bi]
            tstates[si][3] = bi
            c0, c1 = (_cert_ldrb_bounds if op == OP_STRB_MEM else _cert_ldr32_bounds)(
                facts, regs[a], init_regs[bl - 1], init_regs[ll - 1], certs_buf, allow_dummy_oob=allow_dummy_oob)
            nd["cert0"], nd["cert1"] = c0, c1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == OP_CSEL:
            rf = imm >> 4
            lo_row, hi_row = csel_bounds[pc]
            nd["place_off"] = _build_csel19_cert(
                facts, regs[b], regs[rf], lo_row, hi_row, certs_buf, allow_dummy=allow_dummy_oob,
            )
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_sub(_r_var(v_new), lo_row), _r_sub(hi_row, _r_var(v_new))]
            dst_p = 1 if (fp == 1 and ((pm >> b) & 1) == 1 and ((pm >> rf) & 1) == 1) else 0
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, dst_p), fp, v_new)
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


def build_stage19_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build Stage-19 `(bundle_bytes, certs_bytes, tbuf_bytes, meta)` for an ELF64 `.o`."""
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
            _decode_x86_fn_s19(fn_code, fn_off, rela_map, sym_to_fi)
            if is_x86 else
            _decode_arm64_fn_s19(fn_code, fn_off, rela_map, sym_to_fi)
        )
        sp["_insns"] = insns
        if "build_places" in sp:
            sp["places"] = sp["build_places"](insns)
        prog_b, states_b, tstates, fmeta = _build_fn_prog_states19(insns, sp, fn_specs, is_x86, certs_buf)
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
        bufs = _norm_bufs19(sp.get("bufs", []))
        use_r = 1 if sp.get("use_range_want", False) else 0
        wlo = sp.get("want_lo", 0)
        whi = sp.get("want_hi", 0)
        desc = bytearray(64)
        struct.pack_into("<8I", desc, 0, sp["init_pub_mask"], sp.get("ret_pub_req", 1),
                         len(bufs), st_off, use_r, wlo, whi, 0)
        for bi, (bl, ll, bp, brw) in enumerate(bufs):
            struct.pack_into("<4H", desc, 32 + bi * 8, bl, ll, bp, brw)
        tbuf[t_tbl_off + fi * 64:t_tbl_off + (fi + 1) * 64] = desc
    return bytes(bundle), bytes(certs_buf), bytes(tbuf), {"fn_metas": fn_metas, "fn_entries": fn_entries}


def _build_ct_write_subject(is_x86, tmpdir):
    """Build Stage-19 proof + `ExpectedContract` for real compiled `verifier_ct_write_subject.ode`."""
    arch = "x86_64" if is_x86 else "arm64"
    with open(CT_WRITE_SRC, "r", encoding="utf-8") as f:
        src = f.read()
    elf, syms = _compile_multi_elf(
        src, ["v_ct_clamp_copy", "v_ct_select_u32", "v_ct_transform"],
        "v_ct_transform", arch, tmpdir,
    )
    h0_sym, h1_sym, top_sym = syms[0], syms[1], syms[2]

    # Entry lanes: (out, out_len, src, n, cap)
    bo, lo, bs, ls, vc = (2, 3, 4, 5, 6) if is_x86 else (1, 2, 3, 4, 5)
    common_pre = (
        _buf_pre_facts(bo, lo) + _buf_pre_facts(bs, ls)
        + [
            _r_ge(_r_var(lo), _r_const(64)), _r_le(_r_var(lo), _r_const(64)),
            _r_ge(_r_var(ls), _r_const(8)), _r_le(_r_var(ls), _r_const(63)),
            _r_ge(_r_var(vc), _r_const(0)), _r_le(_r_var(vc), _r_const(255)),
        ]
    )
    common_pub = _m(bo - 1, lo - 1, bs - 1, ls - 1)  # `cap` KEPT OUT OF TRACE!
    common_bufs = [(bo, lo, 0, 1), (bs, ls, 0, 0)]  # `out` writable (brw=1, bp=0), `src` ro (brw=0, bp=0)

    # h0: v_ct_clamp_copy — returns `out + 63` in rax on x86-64, `out` in x0 on arm64
    h0_want = _r_add(_r_var(bo), _r_const(63)) if is_x86 else _r_var(bo)
    h0_cm = _m(0, 6, 7, 8) if is_x86 else _m(0, 8, 9, 12, 13)
    h0_spec = {
        "sym_name": h0_sym, "n_args": 5, "clobber_mask": h0_cm,
        "init_pub_mask": common_pub, "ret_pub_req": 1, "bufs": common_bufs,
        "use_range_want": False, "want": h0_want, "want_row": h0_want, "pre_facts": common_pre,
    }
    def _h0_places(insns):
        h0_spec["ldrb_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        h0_spec["strb_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_STRB_MEM}
        h0_spec["csel_bounds"] = {i: (_r_const(0), _r_const(255)) for i, x in enumerate(insns) if x[0] == OP_CSEL}
        back_tgt = [x[3] for i, x in enumerate(insns) if x[0] == 11 and x[3] <= i][0]
        r_i = 8  # r11 (reg 8 on x86-64) or x8 (reg 8 on arm64)!
        v_i = vc + 1
        h_regs = [[0] * 32 for _ in range(16)]
        h_regs[bo - 1] = _r_var(bo)
        h_regs[lo - 1] = _r_var(lo)
        h_regs[bs - 1] = _r_var(bs)
        h_regs[ls - 1] = _r_var(ls)
        h_regs[vc - 1] = _r_var(vc)
        h_regs[r_i] = _r_var(v_i)
        if is_x86:
            h_regs[0] = _r_add(_r_var(bo), _r_const(63))
        h_invs = common_pre + [_r_ge(_r_var(v_i), _r_const(0)), _r_le(_r_var(v_i), _r_var(lo))]
        def _sub(regs, _facts):
            out = [_r_var(k) for k in range(1, 17)]
            out[v_i - 1] = list(regs[r_i])
            return out
        h_rv = _m(0, bo - 1, lo - 1, bs - 1, ls - 1, vc - 1, r_i) if is_x86 else _m(bo - 1, lo - 1, bs - 1, ls - 1, vc - 1, r_i)
        h_pm = _m(0, bo - 1, lo - 1, bs - 1, ls - 1, r_i) if is_x86 else _m(bo - 1, lo - 1, bs - 1, ls - 1, r_i)
        return {
            back_tgt: {
                "n_vars": v_i, "head_regs": h_regs,
                "head_rv": h_rv, "head_pm": h_pm,
                "invs": h_invs, "meas_row": _r_sub(_r_var(lo), _r_var(v_i)),
                "subst_fn": _sub,
            },
        }
    h0_spec["build_places"] = _h0_places

    # h1: v_ct_select_u32(a, b, key) — all 3 inputs KEPT OUT OF TRACE!
    va, vb, vk = (2, 3, 4) if is_x86 else (1, 2, 3)
    h1_pre = [
        _r_ge(_r_var(va), _r_const(0)), _r_le(_r_var(va), _r_const(65535)),
        _r_ge(_r_var(vb), _r_const(0)), _r_le(_r_var(vb), _r_const(65535)),
        _r_ge(_r_var(vk), _r_const(0)), _r_le(_r_var(vk), _r_const(65535)),
    ]
    h1_cm = _m(0) if is_x86 else _m(0, 12)
    h1_spec = {
        "sym_name": h1_sym, "n_args": 3, "clobber_mask": h1_cm,
        "init_pub_mask": 0, "ret_pub_req": 0, "bufs": [],
        "use_range_want": True, "want_lo": 0, "want_hi": 65535, "pre_facts": h1_pre,
    }
    def _h1_places(insns):
        h1_spec["csel_bounds"] = {i: (_r_const(0), _r_const(65535)) for i, x in enumerate(insns) if x[0] == OP_CSEL}
        return {}
    h1_spec["build_places"] = _h1_places

    # top: v_ct_transform
    top_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13)
    top_spec = {
        "sym_name": top_sym, "n_args": 5, "clobber_mask": top_cm,
        "init_pub_mask": common_pub, "ret_pub_req": 0, "bufs": common_bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": 65535, "pre_facts": common_pre,
    }
    def _top_places(insns):
        call_pcs = [i for i, x in enumerate(insns) if x[0] == 18]
        assert len(call_pcs) == 2, f"expected 2 calls in v_ct_transform, got {call_pcs}"
        top_spec["call_buf_map"] = {call_pcs[0]: [0, 1]}
        top_spec["ldrb_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        top_spec["str32_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_STR_U32_MEM}
        top_spec["csel_bounds"] = {i: (_r_const(0), _r_const(255)) for i, x in enumerate(insns) if x[0] == OP_CSEL}
        return {}
    top_spec["build_places"] = _top_places

    b, c, t, meta = build_stage19_module_bundle(elf, [h0_spec, h1_spec, top_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract19(
        is_x86, top_sym, 5, top_cm, common_pub, 0,
        common_bufs, 1, 0, 65535, None, common_pre,
    )
    return elf, proof, expect, top_sym, (b, c, t, meta)


def _build_mini_verifier_subject19(is_x86, tmpdir):
    """Build Stage-19 proof + `ExpectedContract` for 3-fn `verifier_mini_farkas.ode`."""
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
    h0_cm = _m(0, 3, 4, 7, 8) if is_x86 else _m(0, 7, 8, 9, 12, 13, 14)
    h0_spec = {
        "sym_name": h0_sym, "n_args": 2, "clobber_mask": h0_cm,
        "init_pub_mask": h0_pub, "ret_pub_req": 1, "bufs": [(b0, l0, 1, 0)],
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": h0_pre,
    }
    def _h0_places(insns):
        h0_spec["ldrb_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        h0_spec["ldr32_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM}
        return {}
    h0_spec["build_places"] = _h0_places

    h1_pre = _buf_pre_facts(b0, l0) + [_r_ge(_r_var(l0), _r_const(0)), _r_le(_r_var(l0), _r_const(4096))]
    h1_pub = _m(b0 - 1, l0 - 1)
    h1_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)
    h1_spec = {
        "sym_name": h1_sym, "n_args": 2, "clobber_mask": h1_cm,
        "init_pub_mask": h1_pub, "ret_pub_req": 1, "bufs": [(b0, l0, 1, 0)],
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": h1_pre,
    }
    def _h1_places(insns):
        h1_spec["ldr32_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM}
        back_tgt = [x[3] for i, x in enumerate(insns) if x[0] == 11 and x[3] <= i][0]
        cmp_ins = insns[back_tgt] if insns[back_tgt][0] == 8 else insns[back_tgt + 1]
        r_i, r_k = cmp_ins[1], cmp_ins[2]
        r_acc = 2 if is_x86 else 9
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
    top_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)
    top_spec = {
        "sym_name": top_sym, "n_args": 4, "clobber_mask": top_cm,
        "init_pub_mask": top_pub, "ret_pub_req": 1,
        "bufs": [(te, tn, 1, 0), (tc, tcn, 1, 0)],
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": top_pre,
    }
    def _top_places(insns):
        call_pcs = [i for i, x in enumerate(insns) if x[0] == 18]
        assert len(call_pcs) == 2, f"expected 2 calls in top, got {call_pcs}"
        top_spec["call_buf_map"] = {call_pcs[0]: [0], call_pcs[1]: [1]}
        return {}
    top_spec["build_places"] = _top_places

    b, c, t, meta = build_stage19_module_bundle(elf, [h0_spec, h1_spec, top_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract19(
        is_x86, top_sym, 4, top_cm, top_pub, 1,
        [(te, tn, 1, 0), (tc, tcn, 1, 0)], 1, 0, 1, None, top_pre,
    )
    return elf, proof, expect, top_sym, (b, c, t, meta)


def _pack_stage19_arch(args):
    src_path, arch, out_o, out_proof = args
    prebuilt = os.environ.get("ODE_STAGE19_PREBUILT_DIR")
    if prebuilt:
        cand_o = os.path.join(prebuilt, f"s19_{arch}.o")
        cand_p = os.path.join(prebuilt, f"s19_{arch}.o.proof")
        cand_b = os.path.join(prebuilt, f"s19_{arch}.src.b3")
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
            fn_name="v_verify_selfhost19_elf64",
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


def _run_ct_write_native_oracle(ct_elf, top_sym, td):
    """Execute the Stage-19-audited `verifier_ct_write_subject.o` live on host silicon."""
    parsed = ode_audit.parse_elf64(ct_elf)
    tsec = parsed["by_name"][".text"][0]
    code = bytearray(ct_elf[tsec["offset"]:tsec["offset"] + tsec["size"]])
    syms = parsed["symbols"]
    top_off = [s["value"] for s in syms if s["name"] == top_sym][0]
    for rsec in parsed["by_name"].get(".rela.text") or []:
        rd = ct_elf[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for off in range(0, len(rd), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rd, off)
            s_idx = r_info >> 32
            tgt = syms[s_idx]["value"]
            if IS_LINUX_X86:
                struct.pack_into("<i", code, r_off, (tgt + r_add) - r_off)
            else:
                disp26 = ((tgt - r_off) >> 2) & 0x03FFFFFF
                w = struct.unpack_from("<I", code, r_off)[0]
                struct.pack_into("<I", code, r_off, (w & 0xFC000000) | disp26)
    f_code = os.path.join(td, "ct_write_code.bin")
    with open(f_code, "wb") as f:
        f.write(code)
    c_src = os.path.join(td, "ct_write_oracle.c")
    bin_p = os.path.join(td, "ct_write_oracle")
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
typedef uint64_t (*fn_ct_t)(uint8_t *, uint64_t, const uint8_t *, uint64_t, uint64_t);
int main(int argc, char **argv) {
    uint8_t *m = (uint8_t *)load_exec(argv[1]);
    fn_ct_t fn = (fn_ct_t)(m + strtoull(argv[2], NULL, 10));
    uint64_t ns[] = {8, 9, 16, 31, 63};
    uint64_t caps[] = {0, 1, 50, 128, 255};
    int checks = 0;
    for (int ni = 0; ni < 5; ni++) {
        uint64_t n = ns[ni];
        for (int ci = 0; ci < 5; ci++) {
            uint64_t cap = caps[ci];
            uint8_t src[64], out[64], want[64];
            memset(out, 0xAA, 64);
            for (uint64_t i = 0; i < 64; i++) src[i] = (uint8_t)((i * 37 + ni * 19 + ci * 73 + 11) & 255);
            for (uint64_t i = 0; i < 64; i++) {
                if (i < n) want[i] = (src[i] < cap) ? src[i] : (uint8_t)cap;
                else want[i] = 0;
            }
            uint64_t lo = src[0], hi = src[1];
            uint32_t w0 = (uint32_t)((cap < hi) ? lo : hi);
            uint32_t w1 = (uint32_t)((lo < cap) ? hi : lo);
            want[0] = (uint8_t)(w0 & 255); want[1] = (uint8_t)((w0 >> 8) & 255);
            want[2] = (uint8_t)((w0 >> 16) & 255); want[3] = (uint8_t)((w0 >> 24) & 255);
            want[4] = (uint8_t)(w1 & 255); want[5] = (uint8_t)((w1 >> 8) & 255);
            want[6] = (uint8_t)((w1 >> 16) & 255); want[7] = (uint8_t)((w1 >> 24) & 255);
            uint64_t want_ret = (cap < hi) ? lo : hi;
            uint64_t got_ret = fn(out, 64, src, n, cap);
            if (got_ret != want_ret) {
                fprintf(stderr, "ret mismatch n=%llu cap=%llu got=%llu want=%llu\\n",
                        (unsigned long long)n, (unsigned long long)cap,
                        (unsigned long long)got_ret, (unsigned long long)want_ret);
                return 20;
            }
            if (memcmp(out, want, 64) != 0) {
                fprintf(stderr, "out mismatch n=%llu cap=%llu\\n",
                        (unsigned long long)n, (unsigned long long)cap);
                return 21;
            }
            checks++;
        }
    }
    printf("CT_WRITE_ORACLE_OK %d/%d\\n", checks, checks);
    return 0;
}
""")
    cc = "clang" if IS_MAC_ARM else "gcc"
    r = subprocess.run([cc, "-O2", c_src, "-o", bin_p], capture_output=True, text=True)
    assert r.returncode == 0, f"ct oracle cc failed: {r.stderr}"
    r2 = subprocess.run([bin_p, f_code, str(top_off)], capture_output=True, text=True)
    assert r2.returncode == 0 and "CT_WRITE_ORACLE_OK 25/25" in r2.stdout, f"ct oracle failed: {r2.stdout}\n{r2.stderr}"


def _tbuf_desc_off(tbuf_bytes, fi):
    return struct.unpack_from("<I", tbuf_bytes, 8)[0] + fi * 64


def _tbuf_state_off(tbuf_bytes, fi, si):
    td = _tbuf_desc_off(tbuf_bytes, fi)
    st_off = struct.unpack_from("<I", tbuf_bytes, td + 12)[0]
    return st_off + si * 16


def _bundle_state_off(bundle_bytes, fi, si):
    tbl_off = struct.unpack_from("<I", bundle_bytes, 16)[0]
    s_off = struct.unpack_from("<I", bundle_bytes, tbl_off + fi * 64 + 28)[0]
    return s_off + si * 64


def _build_stage19_mutants(is_x86, elf, b, c, t, expect, meta):
    """Build 13 adversarial mutants covering every Stage-19 soundness invariant."""
    mutants = []
    arch_tag = "x86" if is_x86 else "arm64"
    f0_nodes = meta["fn_metas"][0]["nodes"]
    f0_insns = meta["fn_metas"][0]["insns"]
    f2_nodes = meta["fn_metas"][2]["nodes"]
    f2_insns = meta["fn_metas"][2]["insns"]

    strb_si = next(si for si, nd in enumerate(f0_nodes) if f0_insns[nd["pc"]][0] == OP_STRB_MEM)
    str32_si = next(si for si, nd in enumerate(f2_nodes) if f2_insns[nd["pc"]][0] == OP_STR_U32_MEM)
    csel_si = next(si for si, nd in enumerate(f0_nodes) if f0_insns[nd["pc"]][0] == OP_CSEL)
    call_si = next(si for si, nd in enumerate(f2_nodes) if f2_insns[nd["pc"]][0] == 18 and f2_insns[nd["pc"]][3] == 0)

    # M1: OP_STRB_MEM bad upper bound cert (corrupt cert1 in certs)
    c1 = bytearray(c)
    c1_off = f0_nodes[strb_si]["cert1"]
    c1[c1_off + 8] ^= 1
    mutants.append((f"{arch_tag}_M1_strb_oob_cert", elf, pack_stage16_proof_container(b, bytes(c1), t), expect, 0))

    # M2: OP_STR_U32_MEM bad 4-byte upper bound cert (corrupt cert1 in certs)
    c2 = bytearray(c)
    c2_off = f2_nodes[str32_si]["cert1"]
    c2[c2_off + 8] ^= 1
    mutants.append((f"{arch_tag}_M2_str32_oob_cert", elf, pack_stage16_proof_container(b, bytes(c2), t), expect, 0))

    # M3: Store to a read-only buffer (set h0's out brw=0 in tbuf)
    t3 = bytearray(t)
    struct.pack_into("<H", t3, _tbuf_desc_off(t, 0) + 32 + 6, 0)
    mutants.append((f"{arch_tag}_M3_store_to_readonly_buf", elf, pack_stage16_proof_container(b, c, bytes(t3)), expect, 0))

    # M4: Flip top-fn brw in expect vs tbuf (Bob's ExpectedContract mismatch!)
    e4 = bytearray(expect)
    struct.pack_into("<H", e4, 64 + 6, 0)
    mutants.append((f"{arch_tag}_M4_expect_brw_mismatch", elf, pack_stage16_proof_container(b, c, t), bytes(e4), 0))

    # M5: Store with kept-out-of-trace address register (`pub[addr] == 0`)
    addr_reg = f0_insns[f0_nodes[strb_si]["pc"]][1]
    t5 = bytearray(t)
    so5 = _tbuf_state_off(t, 0, strb_si)
    old_pm = struct.unpack_from("<I", t5, so5)[0]
    struct.pack_into("<I", t5, so5, old_pm & ~(1 << addr_reg))
    mutants.append((f"{arch_tag}_M5_strb_off_trace_addr", elf, pack_stage16_proof_container(b, c, bytes(t5)), expect, 0))

    # M6: Trace laundering — mark writable buffer `bp = 1` while storing kept-out-of-trace value (`pub[val] == 0`)
    t6 = bytearray(t)
    e6 = bytearray(expect)
    struct.pack_into("<H", t6, _tbuf_desc_off(t, 0) + 32 + 4, 1)
    struct.pack_into("<H", t6, _tbuf_desc_off(t, 2) + 32 + 4, 1)
    struct.pack_into("<H", e6, 64 + 4, 1)
    mutants.append((f"{arch_tag}_M6_store_trace_laundering", elf, pack_stage16_proof_container(b, c, bytes(t6)), bytes(e6), 0))

    # M7: OP_CALL escalating read-only caller buffer (p_brw=0) to writable callee buffer (c_brw=1)
    t7 = bytearray(t)
    e7 = bytearray(expect)
    struct.pack_into("<H", t7, _tbuf_desc_off(t, 2) + 32 + 6, 0)
    struct.pack_into("<H", e7, 64 + 6, 0)
    mutants.append((f"{arch_tag}_M7_call_ro_to_rw_escalation", elf, pack_stage16_proof_container(b, c, bytes(t7)), bytes(e7), 0))

    # M8: OP_CALL writable buffer bp mismatch (`c_brw=1`, `c_bp=0 != p_bp=1`)
    t8 = bytearray(t)
    e8 = bytearray(expect)
    struct.pack_into("<H", t8, _tbuf_desc_off(t, 2) + 32 + 4, 1)
    struct.pack_into("<H", e8, 64 + 4, 1)
    mutants.append((f"{arch_tag}_M8_call_rw_bp_launder", elf, pack_stage16_proof_container(b, c, bytes(t8)), bytes(e8), 0))

    # M9: OP_CALL aliasing writable callee buffer 0 with callee buffer 1 (entry 1 p_bi at offset +32 -> 0)
    c9 = bytearray(c)
    cb_off = meta["fn_metas"][2]["tstates"][call_si][3]
    struct.pack_into("<I", c9, cb_off + 32, 0)
    mutants.append((f"{arch_tag}_M9_call_rw_alias_bufs_raw", elf, pack_stage16_proof_container(b, bytes(c9), t), expect, 0))

    # M10: OP_CSEL when flags are not valid (`flags_valid = 0`)
    b10 = bytearray(b)
    struct.pack_into("<I", b10, _bundle_state_off(b, 0, csel_si) + 20, 0)
    mutants.append((f"{arch_tag}_M10_csel_flags_invalid", elf, pack_stage16_proof_container(bytes(b10), c, t), expect, 0))

    # M11: OP_CSEL forging `pub[dst] = 1` when condition is kept out of trace (`fp = 0`)
    csel_succ = f0_nodes[csel_si]["succ0"]
    csel_dst = f0_insns[f0_nodes[csel_si]["pc"]][1]
    t11 = bytearray(t)
    so11 = _tbuf_state_off(t, 0, csel_succ)
    pm11 = struct.unpack_from("<I", t11, so11)[0]
    struct.pack_into("<I", t11, so11, pm11 | (1 << csel_dst))
    mutants.append((f"{arch_tag}_M11_csel_forge_pub_marked_cond", elf, pack_stage16_proof_container(b, c, bytes(t11)), expect, 0))

    # M12: OP_CSEL invalid bound (corrupt `hi_row` byte in certs)
    c12 = bytearray(c)
    co12 = f0_nodes[csel_si]["place_off"]
    hi_off12 = struct.unpack_from("<I", c12, co12 + 4)[0]
    c12[hi_off12] ^= 1
    mutants.append((f"{arch_tag}_M12_csel_bad_bound", elf, pack_stage16_proof_container(b, bytes(c12), t), expect, 0))

    # M13: Machine-code tamper — corrupt a real store/csel byte in `.text` (and on x86-64 test non-REX `0x88` high-reg trap `ah`!)
    elf13 = bytearray(elf)
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    if is_x86:
        # Patch `45 88 0a` (mov [r10], r9b) -> `88 22 90` (non-REX `mov [rdx], ah` + nop): MUST BE REJECTED!
        tbytes = bytes(elf13[tsec["offset"]:tsec["offset"] + tsec["size"]])
        pos = tbytes.find(b"\x45\x88\x0a")
        assert pos >= 0, "expected `45 88 0a` in x86 ct_write .text"
        elf13[tsec["offset"] + pos:tsec["offset"] + pos + 3] = b"\x88\x22\x90"
        mutants.append(("x86_M13_nonrex_0x88_ah_trap", bytes(elf13), pack_stage16_proof_container(b, c, t), expect, 0))
    else:
        # Patch `strb w7, [x12]` -> `strb w7, [x12, #1]` (nonzero imm12 offset!): MUST BE REJECTED!
        tbytes = bytes(elf13[tsec["offset"]:tsec["offset"] + tsec["size"]])
        found = False
        for off in range(0, len(tbytes), 4):
            w = struct.unpack_from("<I", tbytes, off)[0]
            if (w >> 10) == 933888:
                struct.pack_into("<I", elf13, tsec["offset"] + off, w | (1 << 10))
                found = True
                break
        assert found, "expected `strb wS, [xAddr, #0]` in arm64 ct_write .text"
        mutants.append(("arm64_M13_strb_nonzero_offset_tamper", bytes(elf13), pack_stage16_proof_container(b, c, t), expect, 0))

    return mutants


_ALIAS_CALL_SRC = """\
fn rw_leaf(dst: 64 bytes, dn: number, src: 64 bytes, sn: number) -> u64
    requires dn >= 8, dn <= 64, sn >= 8, sn <= 64
    returns 1 below 2
    trace depends on dst, dn, src, sn
{
    var p: u64 := 0
    let x: u64 := src[p]
    dst[p] := x
    return 1
}

fn rw_caller_alias(buf: 64 bytes, n: number) -> u64
    requires n >= 8, n <= 64
    returns 1 below 2
    trace depends on buf, n
{
    let r: u64 := rw_leaf(buf, n, buf, n)
    return r
}
"""


def _build_isolated_call_rw_mutants(is_x86, tmpdir):
    """Build 3 isolated `v_call_bufs_rw19` mutants where caller performs NO direct stores.

    Every Stage-17 containment Farkas cert in `v_call_bufs17` is 100% VALID, so
    ONLY Stage 19's `v_call_bufs_rw19` / `v_call_buf_rw_disj19` rejects them!
    """
    arch = "x86_64" if is_x86 else "arm64"
    tag = "x86" if is_x86 else "arm64"
    elf, syms = _compile_multi_elf(_ALIAS_CALL_SRC, ["rw_leaf", "rw_caller_alias"], "rw_caller_alias", arch, tmpdir)
    h0_sym, top_sym = syms[0], syms[1]

    da, dn, sa, sn = (2, 3, 4, 5) if is_x86 else (1, 2, 3, 4)
    h0_pre = (
        _buf_pre_facts(da, dn) + _buf_pre_facts(sa, sn)
        + [_r_ge(_r_var(dn), _r_const(8)), _r_le(_r_var(dn), _r_const(64)),
           _r_ge(_r_var(sn), _r_const(8)), _r_le(_r_var(sn), _r_const(64))]
    )
    h0_pub = _m(da - 1, dn - 1, sa - 1, sn - 1)
    h0_cm = _m(0, 6, 7, 8) if is_x86 else _m(0, 7, 8, 9, 12, 13)
    h0_spec = {
        "sym_name": h0_sym, "n_args": 4, "clobber_mask": h0_cm,
        "init_pub_mask": h0_pub, "ret_pub_req": 1,
        "bufs": [(da, dn, 0, 1), (sa, sn, 0, 0)],  # dst writable (brw=1, bp=0), src ro (brw=0, bp=0)
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": h0_pre,
    }
    def _h0_pl(insns):
        h0_spec["ldrb_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        h0_spec["strb_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_STRB_MEM}
        return {}
    h0_spec["build_places"] = _h0_pl

    ba, bn = (2, 3) if is_x86 else (1, 2)
    top_pre = _buf_pre_facts(ba, bn) + [_r_ge(_r_var(bn), _r_const(8)), _r_le(_r_var(bn), _r_const(64))]
    top_pub = _m(ba - 1, bn - 1)
    top_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13)
    top_spec = {
        "sym_name": top_sym, "n_args": 2, "clobber_mask": top_cm,
        "init_pub_mask": top_pub, "ret_pub_req": 1,
        "bufs": [(ba, bn, 0, 1)],  # caller has 1 writable buffer, passes it as BOTH dst & src!
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": top_pre,
    }
    def _top_pl(insns):
        cpcs = [i for i, x in enumerate(insns) if x[0] == 18]
        assert len(cpcs) == 1
        top_spec["call_buf_map"] = {cpcs[0]: [0, 0]}  # GENUINE ALIAS: BOTH callee bufs map to caller buf 0!
        return {}
    top_spec["build_places"] = _top_pl

    b, c, t, _meta = build_stage19_module_bundle(elf, [h0_spec, top_spec], is_x86)
    expect = build_expected_contract19(
        is_x86, top_sym, 2, top_cm, top_pub, 1, [(ba, bn, 0, 1)], 1, 0, 1, None, top_pre,
    )
    # Every Stage-17 cert is valid; ONLY Stage-19 `v_call_buf_rw_disj19` kills this!
    return [(f"{tag}_M9_isolated_call_rw_alias", elf, pack_stage16_proof_container(b, c, t), expect, 0)]


_CSEL_MARKED_FLAG_SRC = """\
fn csel_pub_ops(a: u64, b: u64, k: u64) -> u64
    requires a <= 255, b <= 255, k <= 255
    returns select(k < 5, a, b) below 256
    trace depends on a, b
{
    return select(k < 5, a, b)
}
"""


def _build_isolated_csel_marked_flag_mutant(is_x86, tmpdir):
    """Build isolated `OP_CSEL` mutant where BOTH operands are in-trace (`pub=1`) and ONLY `fp=0`.

    Forges `pub[dst] = 1` & `ret_pub_req = 1` after `cmov`/`csel` on a kept-out-of-trace
    comparison (`k < 5`), isolating the `fp == 1` check inside `v_csel_pub19`!
    """
    arch = "x86_64" if is_x86 else "arm64"
    tag = "x86" if is_x86 else "arm64"
    elf, syms = _compile_multi_elf(_CSEL_MARKED_FLAG_SRC, ["csel_pub_ops"], "csel_pub_ops", arch, tmpdir)
    top_sym = syms[0]
    va, vb, vk = (2, 3, 4) if is_x86 else (1, 2, 3)
    pre = [
        _r_ge(_r_var(va), _r_const(0)), _r_le(_r_var(va), _r_const(255)),
        _r_ge(_r_var(vb), _r_const(0)), _r_le(_r_var(vb), _r_const(255)),
        _r_ge(_r_var(vk), _r_const(0)), _r_le(_r_var(vk), _r_const(255)),
    ]
    pub = _m(va - 1, vb - 1)  # `a` and `b` in-trace (`pub=1`), `k` KEPT OUT OF TRACE (`pub=0`)!
    cm = _m(0, 6, 7, 8) if is_x86 else _m(0, 7, 8, 9, 12)
    sp = {
        "sym_name": top_sym, "n_args": 3, "clobber_mask": cm,
        "init_pub_mask": pub, "ret_pub_req": 0, "bufs": [],
        "use_range_want": True, "want_lo": 0, "want_hi": 255, "pre_facts": pre,
    }
    def _pl(insns):
        sp["csel_bounds"] = {i: (_r_const(0), _r_const(255)) for i, x in enumerate(insns) if x[0] == OP_CSEL}
        return {}
    sp["build_places"] = _pl
    b, c, t, meta = build_stage19_module_bundle(elf, [sp], is_x86)
    expect_valid = build_expected_contract19(is_x86, top_sym, 3, cm, pub, 0, [], 1, 0, 255, None, pre)
    # Forge `pub[dst] = 1` on EVERY state after `OP_CSEL`, AND set `ret_pub_req = 1` in both `tbuf` and `expect`!
    nodes = meta["fn_metas"][0]["nodes"]
    insns = meta["fn_metas"][0]["insns"]
    csel_si = next(si for si, nd in enumerate(nodes) if insns[nd["pc"]][0] == OP_CSEL)
    csel_dst = insns[nodes[csel_si]["pc"]][1]
    t_mut = bytearray(t)
    struct.pack_into("<I", t_mut, _tbuf_desc_off(t, 0) + 4, 1)  # ret_pub_req = 1
    for si in range(csel_si + 1, len(nodes)):
        so = _tbuf_state_off(t, 0, si)
        pm_s = struct.unpack_from("<I", t_mut, so)[0]
        # Set dst (and r0 on arm64 mov x0, x12 -> ret) in-trace!
        struct.pack_into("<I", t_mut, so, pm_s | (1 << csel_dst) | 1)
    expect_mut = build_expected_contract19(is_x86, top_sym, 3, cm, pub, 1, [], 1, 0, 255, None, pre)
    return [
        (f"{tag}_csel_pub_ops_marked_flag_valid", elf, pack_stage16_proof_container(b, c, t), expect_valid, 1),
        (f"{tag}_M11b_isolated_csel_marked_flag_launder", elf, pack_stage16_proof_container(b, c, bytes(t_mut)), expect_mut, 0),
    ]


class TestVerifierStage19(unittest.TestCase):
    """End-to-end dual-ISA + native-silicon suite for Verifier Stage 19."""

    def test_stage19_dual_verify_and_native_audit(self):
        with tempfile.TemporaryDirectory(prefix="stage19_") as td:
            pack_jobs = [
                (STAGE19_SRC, "x86_64", os.path.join(td, "s19_x86.o"), os.path.join(td, "s19_x86.proof")),
                (STAGE19_SRC, "arm64", os.path.join(td, "s19_arm.o"), os.path.join(td, "s19_arm.proof")),
            ]
            # Use ProcessPoolExecutor (independent processes avoid shared global state in odec).
            with concurrent.futures.ProcessPoolExecutor(max_workers=2) as pool:
                packed = dict(
                    (arch, (out_o, res))
                    for arch, out_o, res in pool.map(_pack_stage19_arch, pack_jobs)
                )
            for arch, (out_o, res) in packed.items():
                self.assertEqual(res["verdict"], "shown", f"Stage 19 {arch} not shown: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"], f"odeverify failed {arch}")
                self.assertTrue(res["verifiers"]["verify2"]["ok"], f"verify2 failed {arch}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE19_CONTRACT, f"CID mismatch {arch}: {res['contract_b32']}")
                self.assertTrue(os.path.isfile(out_o))

            # Also verify `verifier_ct_write_subject.ode` directly on BOTH targets via Lean + Rust!
            for tgt in ("x86_64", "arm64"):
                subj_o = os.path.join(td, f"ct_subj_{tgt}.o")
                subj_p = os.path.join(td, f"ct_subj_{tgt}.proof")
                sr = ode_audit.pack_verified(
                    CT_WRITE_SRC, None, subj_o, subj_p,
                    fn_name="v_ct_transform", target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(sr["verdict"], "shown", f"ct_write_subject {tgt} not shown: {sr}")
                self.assertEqual(sr["contract_b32"], EXPECTED_CT_WRITE_CONTRACT)

            if not (IS_LINUX_X86 or IS_MAC_ARM):
                return

            host_arch = "x86_64" if IS_LINUX_X86 else "arm64"
            host_o = packed[host_arch][0]

            cases = []
            host_ct_elf, host_ct_sym = None, None
            host_mini_elf, host_mini_sym = None, None

            for is_x86 in (1, 0):
                tag = "x86" if is_x86 else "arm64"
                elf, proof, expect, top_sym, (b, c, t, meta) = _build_ct_write_subject(is_x86, td)
                cases.append((f"{tag}_ct_write_valid", elf, proof, expect, 1))
                cases.extend(_build_stage19_mutants(is_x86, elf, b, c, t, expect, meta))
                cases.extend(_build_isolated_call_rw_mutants(is_x86, td))
                cases.extend(_build_isolated_csel_marked_flag_mutant(is_x86, td))
                if (is_x86 == 1 and IS_LINUX_X86) or (is_x86 == 0 and IS_MAC_ARM):
                    host_ct_elf, host_ct_sym = elf, top_sym

                # Stage-18 backwards-compatibility regression: 3-fn `verifier_mini_farkas.ode`
                m_elf, m_proof, m_expect, m_sym, _ = _build_mini_verifier_subject19(is_x86, td)
                cases.append((f"{tag}_mini_verifier_compat_valid", m_elf, m_proof, m_expect, 1))
                if (is_x86 == 1 and IS_LINUX_X86) or (is_x86 == 0 and IS_MAC_ARM):
                    host_mini_elf, host_mini_sym = m_elf, m_sym

            _run_native_cases(
                host_o,
                f"ode_{EXPECTED_STAGE19_CONTRACT}",
                cases,
                td,
            )

            # Live silicon execution of BOTH Stage-19-audited binaries!
            _run_ct_write_native_oracle(host_ct_elf, host_ct_sym, td)
            _run_mini_verifier_native_oracle(host_mini_elf, host_mini_sym, td)


if __name__ == "__main__":
    unittest.main()
