#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 20 (`verifier_stage20.ode`).

Stage 20 (`v_verify_selfhost20_elf64`) composes Stages 8, 13, 14, 16, 17, 18,
and 19 by BLAKE3 digest and adds two real-world capabilities across BOTH
x86-64 and AArch64 ELF64 binaries:
  1. Local stack-frame slot tracking (`OP_STACK_STR = 29`, `OP_STACK_LDR = 30`)
     for 8 64-bit slots `[sp + k*8]` (`k in 0..7`), with exact 95-bit linear
     row propagation, per-slot trace-policy bitmask (`spub`), `OP_CALL` slot
     preservation, `lr_slot` non-aliasing, `OP_SUB_SP`/`OP_ADD_SP` frame
     clearing, and full loop `place` substitution/join verification via the
     optional sidecar table at `tbuf[td_off + 28]`.
  2. Displaced byte and 32-bit loads/stores (`disp in 1..4095` / `4092` on
     `OP_LDRB_MEM = 19`, `OP_LDR_U32_MEM = 24`, `OP_STRB_MEM = 26`,
     `OP_STR_U32_MEM = 27`), verified via Farkas `[addr + disp, addr + disp + w)`
     bounds inside `[base, base + len)` with sound trace-policy enforcement.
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
HASHER = os.path.join(HERE, "examples", "hasher")
ADLER = os.path.join(HERE, "examples", "adler32")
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
    _decode_arm64_fn_s19, _x86_ilen19, _decode_x86_fn_s19,
    _build_csel19_cert, _build_ct_write_subject, _build_mini_verifier_subject19,
)

STAGE20_SRC = os.path.join(VER, "verifier_stage20.ode")
STACK_SUBJ_SRC = os.path.join(VER, "verifier_stack_subject.ode")
HASH_EQ_SRC = os.path.join(HASHER, "hash_eq_ct.ode")
ADLER32_SRC = os.path.join(ADLER, "adler32_unified.ode")
EXPECTED_STAGE20_CONTRACT = "cjutobixsxhdp7t2bnincystqcelbpct55xnxrnqfovq3lal4svq"
EXPECTED_STACK_SUBJ_CONTRACT = "w6myfsek66baapg5x2f4t4ibrw6qnogihdhezig67uxmlszx26lq"

OP_STACK_STR = 29
OP_STACK_LDR = 30


def _cert_disp_mem_bounds20(facts, addr_r, base_r, len_r, disp, width, certs_buf, allow_dummy_oob=False):
    """Build Stage-20 Farkas bounds `(c_lo, c_hi)` for `[addr + disp, addr + disp + width)`."""
    mid_r = _r_sub(addr_r, base_r)
    g_lo = _r_sub(base_r, addr_r)
    g_lo[0] -= (disp + 1)
    g_hi = _r_sub(mid_r, len_r)
    g_hi[0] += (disp + width - 1)
    def mk_raw(g):
        try:
            return _build_farkas_cert(facts, g)
        except Exception:
            if not allow_dummy_oob:
                raise
            return struct.pack("<II", 0, 0) + _enc_row95(g)
    c_lo = _append_aligned(certs_buf, mk_raw(g_lo))
    c_hi = _append_aligned(certs_buf, _enc_row95(mid_r) + mk_raw(g_hi))
    return c_lo, c_hi


def _decode_arm64_fn_s20(code, fn_off, rela_map, sym_to_fi):
    """Decode an AArch64 function body into Stage-20 (op, a, b, imm) records."""
    assert len(code) % 4 == 0
    insns = []
    n_calls = 0
    for wi in range(len(code) // 4):
        w = struct.unpack_from("<I", code, wi * 4)[0]
        top10 = w >> 22
        imm12 = (w >> 10) & 4095
        rn, rt = (w >> 5) & 31, w & 31
        if top10 == 996 and rn == 31 and imm12 < 8 and rt < 16:
            insns.extend([(OP_STACK_STR, rt, 0, imm12), (13, 0, 0, 0)])
        elif top10 == 997 and rn == 31 and imm12 < 8 and rt < 16:
            insns.extend([(OP_STACK_LDR, rt, 0, imm12), (13, 0, 0, 0)])
        elif top10 == 229 and imm12 > 0 and rn < 16 and rt < 16:
            insns.extend([(OP_LDRB_MEM, rt, rn, imm12), (13, 0, 0, 0)])
        elif top10 == 741 and 1 <= imm12 <= 1023 and rn < 16 and rt < 16:
            insns.extend([(OP_LDR_U32_MEM, rt, rn, imm12 * 4), (13, 0, 0, 0)])
        elif top10 == 228 and imm12 > 0 and rn < 16 and rt < 16:
            insns.extend([(OP_STRB_MEM, rn, rt, imm12), (13, 0, 0, 0)])
        elif top10 == 740 and 1 <= imm12 <= 1023 and rn < 16 and rt < 16:
            insns.extend([(OP_STR_U32_MEM, rn, rt, imm12 * 4), (13, 0, 0, 0)])
        else:
            one_ins, one_c = _decode_arm64_fn_s19(code[wi * 4:(wi + 1) * 4], fn_off + wi * 4, rela_map, sym_to_fi)
            for op, a, b, imm in one_ins:
                if op in (10, 11):
                    imm = 2 * wi + imm
                insns.append((op, a, b, imm))
            n_calls += one_c
    return insns, n_calls


def _x86_ilen20(code, pc):
    n = len(code)
    if pc >= n:
        return 0
    b0 = code[pc]
    # Stack [rsp] / [rsp+disp8] (slots 0..7) — must check before _x86_ilen16's loose REX+0x89 rule!
    if b0 in (0x48, 0x4C) and pc + 4 <= n and code[pc + 1] in (0x89, 0x8B):
        m, s = code[pc + 2], code[pc + 3]
        if s == 0x24 and (m & 7) == 4:
            mod = m >> 6
            if mod == 0:
                return 4
            if mod == 1 and pc + 5 <= n:
                d = code[pc + 4]
                if d in (8, 16, 24, 32, 40, 48, 56):
                    return 5
    # Non-REX displaced ldrb / ldr32 / strb / str32 (mod in {1, 2})
    if b0 == 0x0F and pc + 4 <= n and code[pc + 1] == 0xB6:
        m = code[pc + 2]
        if (m & 7) not in (4, 5):
            if (m >> 6) == 1 and 1 <= code[pc + 3] <= 127:
                return 4
            if (m >> 6) == 2 and pc + 7 <= n:
                d = struct.unpack_from("<I", code, pc + 3)[0]
                if 1 <= d <= 4095:
                    return 7
    if b0 in (0x88, 0x89, 0x8B) and pc + 3 <= n:
        m = code[pc + 1]
        if (m & 7) not in (4, 5) and (b0 != 0x88 or ((m >> 3) & 7) < 4):
            max_d = 4095 if b0 == 0x88 else 4092
            if (m >> 6) == 1 and 1 <= code[pc + 2] <= 127:
                return 3
            if (m >> 6) == 2 and pc + 6 <= n:
                d = struct.unpack_from("<I", code, pc + 2)[0]
                if 1 <= d <= max_d:
                    return 6
    # REX displaced ldrb / ldr32 / strb / str32 (mod in {1, 2})
    if b0 in (0x40, 0x41, 0x44, 0x45) and pc + 4 <= n:
        b1 = code[pc + 1]
        if b1 == 0x0F and pc + 5 <= n and code[pc + 2] == 0xB6:
            m = code[pc + 3]
            if (m & 7) not in (4, 5):
                if (m >> 6) == 1 and 1 <= code[pc + 4] <= 127:
                    return 5
                if (m >> 6) == 2 and pc + 8 <= n:
                    d = struct.unpack_from("<I", code, pc + 4)[0]
                    if 1 <= d <= 4095:
                        return 8
        if b1 in (0x88, 0x89, 0x8B):
            m = code[pc + 2]
            if (m & 7) not in (4, 5):
                max_d = 4095 if b1 == 0x88 else 4092
                if (m >> 6) == 1 and 1 <= code[pc + 3] <= 127:
                    return 4
                if (m >> 6) == 2 and pc + 7 <= n:
                    d = struct.unpack_from("<I", code, pc + 3)[0]
                    if 1 <= d <= max_d:
                        return 7
    return _x86_ilen19(code, pc)


def _decode_x86_fn_s20(code, fn_off, rela_map, sym_to_fi):
    """Decode an x86-64 function body into Stage-20 (op, a, b, imm) records."""
    pc = 0
    offs, lens = [], []
    while pc < len(code):
        l = _x86_ilen20(code, pc)
        assert 1 <= l <= len(code) - pc, f"x86 decode20 failed at pc={pc} l={l} bytes={code[pc:pc+8].hex()}"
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
        if l in (4, 5) and b0 in (0x48, 0x4C) and code[pc + 1] in (0x89, 0x8B) and code[pc + 3] == 0x24 and (code[pc + 2] & 7) == 4:
            reg = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((code[pc + 2] >> 3) & 7))
            slot = 0 if l == 4 else (code[pc + 4] // 8)
            insns.append((OP_STACK_STR if code[pc + 1] == 0x89 else OP_STACK_LDR, reg, 0, slot))
        elif b0 == 0x0F and l in (4, 7) and code[pc + 1] == 0xB6 and (code[pc + 2] >> 6) in (1, 2):
            m = code[pc + 2]
            dst = _x86_reg_idx((m >> 3) & 7)
            addr = _x86_reg_idx(m & 7)
            d = code[pc + 3] if l == 4 else struct.unpack_from("<I", code, pc + 3)[0]
            insns.append((OP_LDRB_MEM, dst, addr, d))
        elif b0 in (0x88, 0x89, 0x8B) and l in (3, 6) and (code[pc + 1] >> 6) in (1, 2):
            m = code[pc + 1]
            r = _x86_reg_idx((m >> 3) & 7)
            addr = _x86_reg_idx(m & 7)
            d = code[pc + 2] if l == 3 else struct.unpack_from("<I", code, pc + 2)[0]
            if b0 == 0x8B:
                insns.append((OP_LDR_U32_MEM, r, addr, d))
            else:
                insns.append((OP_STRB_MEM if b0 == 0x88 else OP_STR_U32_MEM, addr, r, d))
        elif b0 in (0x40, 0x41, 0x44, 0x45) and code[pc + 1] == 0x0F and l in (5, 8) and code[pc + 2] == 0xB6 and (code[pc + 3] >> 6) in (1, 2):
            m = code[pc + 3]
            dst = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            addr = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            d = code[pc + 4] if l == 5 else struct.unpack_from("<I", code, pc + 4)[0]
            insns.append((OP_LDRB_MEM, dst, addr, d))
        elif b0 in (0x40, 0x41, 0x44, 0x45) and code[pc + 1] in (0x88, 0x89, 0x8B) and l in (4, 7) and (code[pc + 2] >> 6) in (1, 2):
            b1, m = code[pc + 1], code[pc + 2]
            r = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            addr = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            d = code[pc + 3] if l == 4 else struct.unpack_from("<I", code, pc + 3)[0]
            if b1 == 0x8B:
                insns.append((OP_LDR_U32_MEM, r, addr, d))
            else:
                insns.append((OP_STRB_MEM if b1 == 0x88 else OP_STR_U32_MEM, addr, r, d))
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
            one_ins, one_c = _decode_x86_fn_s19(code[pc:pc + l], fn_off + pc, rela_map, sym_to_fi)
            insns.extend(one_ins)
            n_calls += one_c
    return insns, n_calls


def _build_stack_place20_cert(
    si_srows, si_facts, hi_srows, hi_sv, h_nv, sub_map, certs_buf,
):
    """Build Stage-20 `splace_off` table (8 x 16 B records) for a loop `place`."""
    from test_verifier_stage13 import _build_subst_item
    recs = bytearray(8 * 16)
    for k in range(8):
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


def _build_fn_prog_states20(insns, fn_spec, all_specs, is_x86, certs_buf):
    """Build Stage-20 `(prog_bytes, states_bytes, tstates, sstates_or_None, meta)`."""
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
    strb_buf_idx = fn_spec.get("strb_buf_idx", {})
    str32_buf_idx = fn_spec.get("str32_buf_idx", {})
    csel_bounds = fn_spec.get("csel_bounds", {})
    call_buf_map = fn_spec.get("call_buf_map", {})
    and_hi_map = fn_spec.get("and_hi_map", {})
    shr_hi_map = fn_spec.get("shr_hi_map", {})
    allow_dummy_oob = fn_spec.get("allow_dummy_oob", False)
    use_stack = fn_spec.get(
        "use_stack_sidecar",
        any(op in (OP_STACK_STR, OP_STACK_LDR) for op, _, _, _ in insns),
    )

    row_pool = [[0] * 32]
    def alloc_rows(rows):
        idx = len(row_pool)
        for r in rows:
            row_pool.append(list(r))
        return idx

    init_regs = [_r_var(k + 1) for k in range(16)]
    zero_srows = [[0] * 32 for _ in range(8)]
    zero_sri = alloc_rows(zero_srows)
    nodes, tstates, sstates, visited_places, work = [], [], [], {}, []

    def add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                 sv=0, spub=0, srows=None, sri=None,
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
            "_sv": sv, "_spub": spub, "_srows": sr, "_sri": s_idx,
        })
        tstates.append([pm, fp, nv, 0])
        sstates.append([sv, spub, s_idx, 0])
        return si

    def step_to(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, reg_row=None, fact_row=None):
        if pc in places:
            spec_p = places[pc]
            p_nv = spec_p["n_vars"]
            hi = visited_places.get(pc)
            is_back = hi is not None
            arr_si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                              sv, spub, srows, sri, is_pl=1, reg_row=reg_row, fact_row=fact_row)
            if not is_back:
                h_regs, h_rv, h_pm = spec_p["head_regs"], spec_p["head_rv"], spec_p["head_pm"]
                p_invs, p_meas = spec_p["invs"], spec_p.get("meas_row", None)
                h_sv = spec_p.get("head_sv", 0)
                h_spub = spec_p.get("head_spub", 0)
                h_srows = spec_p.get("head_srows", zero_srows)
                h_m_row = alloc_rows([p_meas]) if p_meas is not None else 0
                hi = add_node(pc, h_regs, p_invs, 0, 0, 0, h_rv, fm, h_pm, 0, max(16, p_nv),
                              h_sv, h_spub, h_srows, None if h_sv else zero_sri, meas_row=h_m_row)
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
                sstates[arr_si][3] = _build_stack_place20_cert(
                    srows, facts, hi_nd["_srows"], hi_nd["_sv"], h_nv, sub_map, certs_buf,
                )
            return arr_si
        si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                      sv, spub, srows, sri, reg_row=reg_row, fact_row=fact_row)
        work.append(si)
        return si

    def expand(si, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, rr, frow):
        nd = nodes[si]
        pc = nd["pc"]
        op, a, b, imm = insns[pc]
        if op == 13:
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, reg_row=rr, fact_row=frow)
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
            nd["succ0"] = step_to(pc + 1, nregs, facts, nfv, nfr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), nfp, nv, sv, spub, srows, sri, fact_row=frow)
        elif op in (8, 9):
            fa = list(regs[a])
            fb = list(regs[b]) if op == 8 else _r_const(imm)
            nfr = alloc_rows([fa, fb])
            nfp = (((pm >> a) & 1) & ((pm >> b) & 1)) if op == 8 else ((pm >> a) & 1)
            nd["succ0"] = step_to(pc + 1, regs, facts, 1, nfr, fid, rv, fm, pm, nfp, nv, sv, spub, srows, sri, reg_row=rr, fact_row=frow)
        elif op == 11:
            nd["succ0"] = step_to(imm, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, reg_row=rr, fact_row=frow)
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
                    tgt_pc, regs, facts + g_rows, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri,
                    reg_row=rr, fact_row=(frow if not g_rows else None),
                )
                nd[c_key] = 0
        elif op == 14:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, imm << 16, pm, fp if nfv else 0, nv, 0, 0, zero_srows, zero_sri, reg_row=rr, fact_row=frow)
        elif op == 15:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, 0, pm, fp if nfv else 0, nv, 0, 0, zero_srows, zero_sri, reg_row=rr, fact_row=frow)
        elif op in (16, 17):
            nfm = ((fm >> 16) << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, pm, fp, nv, sv, spub, srows, sri, reg_row=rr, fact_row=frow)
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
                nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, nrv, nfm, npm, 0, nv, sv, spub, srows, sri, fact_row=frow)
            else:
                nd["place_off"] = _build_call_range_cert(regs, facts, cspec, is_x86, certs_buf, allow_dummy_oob=allow_dummy_oob)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[0] = _r_var(v_new)
                nfacts = facts + [_r_ge(_r_var(v_new), _r_const(cspec["want_lo"])), _r_le(_r_var(v_new), _r_const(cspec["want_hi"]))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, nrv, nfm, npm, 0, v_new, sv, spub, srows, sri)
        elif op in (OP_LDRB_MEM, OP_LDR_U32_MEM):
            bi = ldrb_buf_idx[pc] if op == OP_LDRB_MEM else ldr32_buf_idx[pc]
            bl, ll, bp, _brw = bufs[bi]
            tstates[si][3] = bi
            w = 1 if op == OP_LDRB_MEM else 4
            if imm == 0:
                c0, c1 = (_cert_ldrb_bounds if w == 1 else _cert_ldr32_bounds)(
                    facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], certs_buf)
            else:
                c0, c1 = _cert_disp_mem_bounds20(
                    facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], imm, w, certs_buf, allow_dummy_oob=allow_dummy_oob)
            hi_v = 255 if w == 1 else 4294967295
            nd["cert0"], nd["cert1"] = c0, c1
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi_v))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, bp), 0, v_new, sv, spub, srows, sri)
        elif op in (OP_STRB_MEM, OP_STR_U32_MEM):
            bi = strb_buf_idx[pc] if op == OP_STRB_MEM else str32_buf_idx[pc]
            bl, ll, _bp, _brw = bufs[bi]
            tstates[si][3] = bi
            w = 1 if op == OP_STRB_MEM else 4
            if imm == 0:
                c0, c1 = (_cert_ldrb_bounds if w == 1 else _cert_ldr32_bounds)(
                    facts, regs[a], init_regs[bl - 1], init_regs[ll - 1], certs_buf)
            else:
                c0, c1 = _cert_disp_mem_bounds20(
                    facts, regs[a], init_regs[bl - 1], init_regs[ll - 1], imm, w, certs_buf, allow_dummy_oob=allow_dummy_oob)
            nd["cert0"], nd["cert1"] = c0, c1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, reg_row=rr, fact_row=frow)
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
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, dst_p), fp, v_new, sv, spub, srows, sri)
        elif op == OP_STACK_STR:
            nsrows = [list(r) for r in srows]
            nsrows[imm] = list(regs[a])
            nsv = sv | (1 << imm)
            nspub = _pub_set_bit(spub, imm, (pm >> a) & 1)
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, nsv, nspub, nsrows, None, reg_row=rr, fact_row=frow)
        elif op == OP_STACK_LDR:
            nregs = [list(r) for r in regs]
            nregs[a] = list(srows[imm])
            npm = _pub_set_bit(pm, a, (spub >> imm) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, npm, fp, nv, sv, spub, srows, sri, fact_row=frow)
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
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, _pub_set_bit(pm, a, npb), 0, v_new, sv, spub, srows, sri)
            elif op == OP_AND_IMM:
                tstates[si][3] = imm
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
                nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(imm))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new, sv, spub, srows, sri)
            elif op == OP_SHR_IMM:
                hi = shr_hi_map[pc]
                tstates[si][3] = hi
                nd["cert0"] = _cert_ge_const(facts, regs[a], 0, certs_buf)
                nd["cert1"] = _cert_le_const(facts, regs[a], hi, certs_buf)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
                nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi >> imm))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new, sv, spub, srows, sri)
            elif op == OP_LEA_ADD:
                nregs = [list(r) for r in regs]; nregs[a] = _r_add(regs[b], regs[imm])
                g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
                g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
                npb = ((pm >> b) & 1) & ((pm >> imm) & 1)
                nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), fp, nv, sv, spub, srows, sri, fact_row=frow)
            else:
                nregs = [list(r) for r in regs]; nregs[a] = _r_scale(regs[b], 1 << imm)
                g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
                g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
                npb = (pm >> b) & 1
                nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), 0, nv, sv, spub, srows, sri, fact_row=frow)
        else:
            raise AssertionError(f"Unexpected op {op} at pc={pc}")

    init_rv = _entry_reg_valid(n_args, is_x86)
    step_to(0, init_regs, list(pre_facts), 0, 0, 0, init_rv, 0, init_pub_mask, 0, 16, 0, 0, zero_srows, zero_sri)
    while work:
        wsi = work.pop(0)
        wnd = nodes[wsi]
        expand(wsi, wnd["_regs"], wnd["_facts"], wnd["flags_valid"], wnd["flags_row"],
               wnd["frame_id"], wnd["reg_valid"], wnd["frame_mask"],
               wnd["_pm"], wnd["_fp"], wnd["_nv"],
               wnd["_sv"], wnd["_spub"], wnd["_srows"], wnd["_sri"],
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
    return bytes(prog_buf), bytes(states_buf), tstates, (sstates if use_stack else None), {
        "nodes": nodes, "tstates": tstates, "sstates": sstates if use_stack else None, "insns": insns,
    }


def build_stage20_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build Stage-20 `(bundle_bytes, certs_bytes, tbuf_bytes, meta)` for an ELF64 `.o`."""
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
            _decode_x86_fn_s20(fn_code, fn_off, rela_map, sym_to_fi)
            if is_x86 else
            _decode_arm64_fn_s20(fn_code, fn_off, rela_map, sym_to_fi)
        )
        sp["_insns"] = insns
        if "build_places" in sp:
            sp["places"] = sp["build_places"](insns)
        prog_b, states_b, tstates, sstates, fmeta = _build_fn_prog_states20(insns, sp, fn_specs, is_x86, certs_buf)
        fn_entries.append((sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, tstates, sstates))
        fn_metas.append(fmeta)

    n_fns = len(fn_entries)
    tbl_off = 32
    bundle = bytearray(tbl_off + n_fns * 64)
    struct.pack_into("<8I", bundle, 0, n_fns, text_shndx, symtab_shndx, rela_shndx, tbl_off, 0, 0, 0)
    for fi, (sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, _, _) in enumerate(fn_entries):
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
    t_offs = []
    for fi, (sp, _, _, _, _, _, _, tstates, sstates) in enumerate(fn_entries):
        st_bytes = b"".join(struct.pack("<4I", *ts) for ts in tstates)
        st_off = _append_aligned(tbuf, st_bytes)
        ss_off = 0
        if sstates is not None:
            ss_bytes = b"".join(struct.pack("<4I", *ss) for ss in sstates)
            ss_off = _append_aligned(tbuf, ss_bytes)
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
        t_offs.append((st_off, ss_off))
    return bytes(bundle), bytes(certs_buf), bytes(tbuf), {
        "fn_metas": fn_metas, "fn_entries": fn_entries, "t_offs": t_offs,
    }


def _build_stack_disp_subject(is_x86, tmpdir, allow_dummy_oob=False, pre_n_min=8, pre_out_len=64):
    """Build Stage-20 proof + `ExpectedContract` for real compiled `verifier_stack_subject.ode`."""
    arch = "x86_64" if is_x86 else "arm64"
    with open(STACK_SUBJ_SRC, "r", encoding="utf-8") as f:
        src = f.read()
    elf, syms = _compile_multi_elf(
        src, ["v_ct_min_u64", "v_stack_disp_mix"], "v_stack_disp_mix", arch, tmpdir,
    )
    h0_sym, top_sym = syms[0], syms[1]

    # h0: v_ct_min_u64(a, b)
    ha, hb = (2, 3) if is_x86 else (1, 2)
    h0_pre = [
        _r_ge(_r_var(ha), _r_const(0)), _r_le(_r_var(ha), _r_const(255)),
        _r_ge(_r_var(hb), _r_const(0)), _r_le(_r_var(hb), _r_const(255)),
    ]
    h0_cm = _m(0) if is_x86 else _m(0, 12)
    h0_spec = {
        "sym_name": h0_sym, "n_args": 2, "clobber_mask": h0_cm,
        "init_pub_mask": 0, "ret_pub_req": 0, "bufs": [],
        "use_range_want": True, "want_lo": 0, "want_hi": 255, "pre_facts": h0_pre,
        "allow_dummy_oob": allow_dummy_oob,
    }
    h0_spec["build_places"] = lambda insns: (
        h0_spec.update({"csel_bounds": {i: (_r_const(0), _r_const(255)) for i, x in enumerate(insns) if x[0] == OP_CSEL}})
        or {}
    )

    # top: v_stack_disp_mix(out, out_len, src, n, cap)
    bo, lo, bs, ls, vc = (2, 3, 4, 5, 6) if is_x86 else (1, 2, 3, 4, 5)
    top_pre = (
        _buf_pre_facts(bo, lo) + _buf_pre_facts(bs, ls)
        + [
            _r_ge(_r_var(lo), _r_const(pre_out_len)), _r_le(_r_var(lo), _r_const(pre_out_len)),
            _r_ge(_r_var(ls), _r_const(pre_n_min)), _r_le(_r_var(ls), _r_const(64)),
            _r_ge(_r_var(vc), _r_const(0)), _r_le(_r_var(vc), _r_const(255)),
        ]
    )
    top_pub = _m(bo - 1, lo - 1, bs - 1, ls - 1)
    top_bufs = [(bo, lo, 0, 1), (bs, ls, 0, 0)]
    top_cm = _m(0, 1, 2, 4, 5, 6, 7, 8) if is_x86 else _m(0, 1, 8, 9, 10, 12, 13)
    top_spec = {
        "sym_name": top_sym, "n_args": 5, "clobber_mask": top_cm,
        "init_pub_mask": top_pub, "ret_pub_req": 0, "bufs": top_bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": 17085, "pre_facts": top_pre,
        "use_stack_sidecar": True, "allow_dummy_oob": allow_dummy_oob,
    }
    def _top_places(insns):
        top_spec["ldrb_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        top_spec["ldr32_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM}
        top_spec["strb_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_STRB_MEM}
        top_spec["str32_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_STR_U32_MEM}
        top_spec["csel_bounds"] = {i: (_r_const(0), _r_const(255)) for i, x in enumerate(insns) if x[0] == OP_CSEL}
        back_tgt = [x[3] for i, x in enumerate(insns) if x[0] == 11 and x[3] <= i][0]
        r_i = 6 if is_x86 else 8  # r9 on x86-64, x8 on arm64
        k_src, k_n, k_acc = (1, 2, 5) if is_x86 else (3, 4, 7)
        v_i, v_acc = 17, 18
        h_regs = [[0] * 32 for _ in range(16)]
        h_regs[r_i] = _r_var(v_i)
        h_srows = [[0] * 32 for _ in range(8)]
        h_srows[k_src] = _r_var(bs)
        h_srows[k_n] = _r_var(ls)
        h_srows[k_acc] = _r_var(v_acc)
        hi_acc_ub = _r_add(_r_const(765), _r_scale(_r_var(v_i), 255))
        h_invs = top_pre + [
            _r_ge(_r_var(v_i), _r_const(0)), _r_le(_r_var(v_i), _r_var(ls)),
            _r_ge(_r_var(v_acc), _r_const(0)), _r_le(_r_var(v_acc), hi_acc_ub),
        ]
        def _sub(regs, _facts, srows):
            out = [_r_var(k) for k in range(1, 19)]
            out[v_i - 1] = list(regs[r_i])
            out[v_acc - 1] = list(srows[k_acc])
            return out
        return {
            back_tgt: {
                "n_vars": 18, "head_regs": h_regs, "head_rv": _m(r_i), "head_pm": _m(r_i),
                "head_sv": _m(k_src, k_n, k_acc), "head_spub": _m(k_src, k_n),
                "head_srows": h_srows, "invs": h_invs,
                "meas_row": _r_sub(_r_var(ls), _r_var(v_i)),
                "subst_fn": _sub, "subst_uses_stack": True,
            },
        }
    top_spec["build_places"] = _top_places
    bundle, certs, tbuf, meta = build_stage20_module_bundle(elf, [h0_spec, top_spec], is_x86)
    expect = build_expected_contract19(
        is_x86, top_sym, 5, top_cm, top_pub, 0, top_bufs, 1, 0, 17085, [0] * 32, top_pre,
    )
    return elf, bundle, certs, tbuf, expect, meta


def _pack_single_ode(src_path, fn_name, arch, tmpdir):
    """Compile an existing standalone `.ode` file with `ode_tool.py pack` and return `(elf, sym)`."""
    obj = os.path.join(tmpdir, f"{fn_name}_{arch}.o")
    prf = os.path.join(tmpdir, f"{fn_name}_{arch}.proof")
    r = subprocess.run(
        [sys.executable, os.path.join(LANG, "ode_tool.py"), "pack", src_path,
         "--fn", fn_name, "--target", arch, "--verifier", "verify2",
         "--store", os.path.dirname(src_path), "--out", obj, "--proof", prf],
        capture_output=True, text=True,
    )
    assert r.returncode == 0, f"pack failed for {src_path} ({arch}): {r.stdout}\n{r.stderr}"
    with open(obj, "rb") as f:
        elf = f.read()
    parsed = ode_audit.parse_elf64(elf)
    syms = [s["name"] for s in parsed["symbols"] if s["name"] and s["size"] > 0]
    assert len(syms) == 1, f"expected 1 symbol in {src_path}, got {syms}"
    return elf, syms[0]


def _build_hash_eq_ct_subject(is_x86, tmpdir):
    """Build Stage-20 proof + `ExpectedContract` for real BLAKE3 `hash_eq_ct.ode` (`ct_bytes_eq`)."""
    arch = "x86_64" if is_x86 else "arm64"
    elf, sym = _pack_single_ode(HASH_EQ_SRC, "ct_bytes_eq", arch, tmpdir)
    ba, bb, ln = (2, 3, 4) if is_x86 else (1, 2, 3)
    pre = _buf_pre_facts(ba, ln) + _buf_pre_facts(bb, ln) + [_r_ge(_r_var(ln), _r_const(0)), _r_le(_r_var(ln), _r_const(65536))]
    pub = _m(ba - 1, bb - 1, ln - 1)
    bufs = [(ba, ln, 0, 0), (bb, ln, 0, 0)]
    cm = _m(0, 4, 5, 6, 7) if is_x86 else _m(0, 3, 4, 5, 6, 7, 8)
    sp = {
        "sym_name": sym, "n_args": 3, "clobber_mask": cm,
        "init_pub_mask": pub, "ret_pub_req": 0, "bufs": bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": pre,
    }
    def _places(insns):
        ldrs = [i for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM]
        sp["ldrb_buf_idx"] = {ldrs[0]: 0, ldrs[1]: 1}
        sp["shr_hi_map"] = {i: 511 for i, x in enumerate(insns) if x[0] == OP_SHR_IMM}
        sp["and_hi_map"] = {i: 255 for i, x in enumerate(insns) if x[0] == OP_AND_REG}
        back_tgt = [x[3] for i, x in enumerate(insns) if x[0] == 11 and x[3] <= i][0]
        r_i, r_d = (4, 7) if is_x86 else (3, 4)
        v_i, v_d = 17, 18
        h_regs = [[0] * 32 for _ in range(16)]
        h_regs[ba - 1] = _r_var(ba)
        h_regs[bb - 1] = _r_var(bb)
        h_regs[ln - 1] = _r_var(ln)
        h_regs[r_i] = _r_var(v_i)
        h_regs[r_d] = _r_var(v_d)
        h_rv = _m(ba - 1, bb - 1, ln - 1, r_i, r_d)
        h_pm = _m(ba - 1, bb - 1, ln - 1, r_i)
        if not is_x86:
            h_regs[8] = _r_const(255)
            h_rv |= _m(8)
            h_pm |= _m(8)
        h_invs = pre + [
            _r_ge(_r_var(v_i), _r_const(0)), _r_le(_r_var(v_i), _r_var(ln)),
            _r_ge(_r_var(v_d), _r_const(0)), _r_le(_r_var(v_d), _r_const(1)),
        ]
        def _sub(regs, _facts):
            out = [_r_var(k) for k in range(1, 19)]
            out[v_i - 1] = list(regs[r_i])
            out[v_d - 1] = list(regs[r_d])
            return out
        return {
            back_tgt: {
                "n_vars": 18, "head_regs": h_regs, "head_rv": h_rv, "head_pm": h_pm,
                "invs": h_invs, "meas_row": _r_sub(_r_var(ln), _r_var(v_i)), "subst_fn": _sub,
            },
        }
    sp["build_places"] = _places
    bundle, certs, tbuf, meta = build_stage20_module_bundle(elf, [sp], is_x86)
    expect = build_expected_contract19(
        is_x86, sym, 3, cm, pub, 0, bufs, 1, 0, 1, [0] * 32, pre,
    )
    return elf, bundle, certs, tbuf, expect, meta


def _build_adler32_subject(is_x86, tmpdir):
    """Build Stage-20 proof + `ExpectedContract` for real RFC 1950 `adler32_unified.ode`."""
    arch = "x86_64" if is_x86 else "arm64"
    elf, sym = _pack_single_ode(ADLER32_SRC, "adler32", arch, tmpdir)
    bd, ln = (2, 3) if is_x86 else (1, 2)
    pre = _buf_pre_facts(bd, ln) + [_r_ge(_r_var(ln), _r_const(0)), _r_le(_r_var(ln), _r_const(3))]
    pub = _m(bd - 1, ln - 1)
    bufs = [(bd, ln, 1, 0)]
    cm = _m(0, 3, 4, 5, 6) if is_x86 else _m(0, 2, 3, 4, 5, 6, 7)
    want_hi = 150602494  # (2298 << 16) + 766 < 2^28 (Stage-17 range-contract bound)
    sp = {
        "sym_name": sym, "n_args": 2, "clobber_mask": cm,
        "init_pub_mask": pub, "ret_pub_req": 1, "bufs": bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": want_hi, "pre_facts": pre,
        "prune_dead_jcc": True,
    }
    def _places(insns):
        sp["ldrb_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        back_tgt = [x[3] for i, x in enumerate(insns) if x[0] == 11 and x[3] <= i][0]
        r_i, r_s1, r_s2 = (4, 5, 6) if is_x86 else (2, 3, 4)
        v_i, v_s1, v_s2 = 17, 18, 19
        h_regs = [[0] * 32 for _ in range(16)]
        h_regs[bd - 1] = _r_var(bd)
        h_regs[ln - 1] = _r_var(ln)
        h_regs[r_i] = _r_var(v_i)
        h_regs[r_s1] = _r_var(v_s1)
        h_regs[r_s2] = _r_var(v_s2)
        h_rv = _m(bd - 1, ln - 1, r_i, r_s1, r_s2)
        h_pm = h_rv
        if not is_x86:
            h_regs[5] = _r_const(65521)
            h_rv |= _m(5)
            h_pm |= _m(5)
        h_invs = pre + [
            _r_ge(_r_var(v_i), _r_const(0)), _r_le(_r_var(v_i), _r_var(ln)),
            _r_ge(_r_var(v_s1), _r_const(0)), _r_le(_r_var(v_s1), _r_add(_r_const(1), _r_scale(_r_var(v_i), 255))),
            _r_ge(_r_var(v_s2), _r_const(0)), _r_le(_r_var(v_s2), _r_scale(_r_var(v_i), 766)),
        ]
        def _sub(regs, _facts):
            out = [_r_var(k) for k in range(1, 20)]
            out[v_i - 1] = list(regs[r_i])
            out[v_s1 - 1] = list(regs[r_s1])
            out[v_s2 - 1] = list(regs[r_s2])
            return out
        return {
            back_tgt: {
                "n_vars": 19, "head_regs": h_regs, "head_rv": h_rv, "head_pm": h_pm,
                "invs": h_invs, "meas_row": _r_sub(_r_var(ln), _r_var(v_i)), "subst_fn": _sub,
            },
        }
    sp["build_places"] = _places
    bundle, certs, tbuf, meta = build_stage20_module_bundle(elf, [sp], is_x86)
    expect = build_expected_contract19(
        is_x86, sym, 2, cm, pub, 1, bufs, 1, 0, want_hi, [0] * 32, pre,
    )
    return elf, bundle, certs, tbuf, expect, meta


def _run_stack_subject_native_oracle(elf_bytes, top_sym, td):
    """Execute the Stage-20-audited `verifier_stack_subject.o` live on host silicon."""
    parsed = ode_audit.parse_elf64(elf_bytes)
    tsec = parsed["by_name"][".text"][0]
    code = bytearray(elf_bytes[tsec["offset"]:tsec["offset"] + tsec["size"]])
    syms = parsed["symbols"]
    top_off = [s["value"] for s in syms if s["name"] == top_sym][0]
    for rsec in parsed["by_name"].get(".rela.text") or []:
        rd = elf_bytes[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for off in range(0, len(rd), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rd, off)
            tgt = syms[r_info >> 32]["value"]
            if IS_LINUX_X86:
                struct.pack_into("<i", code, r_off, (tgt + r_add) - r_off)
            else:
                disp26 = ((tgt - r_off) >> 2) & 0x03FFFFFF
                w = struct.unpack_from("<I", code, r_off)[0]
                struct.pack_into("<I", code, r_off, (w & 0xFC000000) | disp26)
    f_code = os.path.join(td, "stack_subj_code.bin")
    with open(f_code, "wb") as f:
        f.write(code)
    c_src = os.path.join(td, "stack_subj_oracle.c")
    bin_p = os.path.join(td, "stack_subj_oracle")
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
typedef uint64_t (*fn_t)(uint8_t *, uint64_t, const uint8_t *, uint64_t, uint64_t);
int main(int argc, char **argv) {
    uint8_t *m = (uint8_t *)load_exec(argv[1]);
    fn_t fn = (fn_t)(m + strtoull(argv[2], NULL, 10));
    uint64_t ns[] = {8, 9, 17, 32, 64};
    uint64_t caps[] = {0, 1, 50, 200, 255};
    int checks = 0;
    for (int ni = 0; ni < 5; ni++) {
        uint64_t n = ns[ni];
        for (int ci = 0; ci < 5; ci++) {
            uint64_t cap = caps[ci];
            uint8_t src[64], out[64];
            memset(out, 0xCC, 64);
            for (uint64_t i = 0; i < 64; i++) src[i] = (uint8_t)((i * 41 + ni * 23 + ci * 71 + 7) & 255);
            uint64_t b0 = (src[0] < cap) ? src[0] : cap;
            uint64_t b1 = (src[1] < cap) ? src[1] : cap;
            uint64_t w4 = ((uint32_t)src[4] | ((uint32_t)src[5] << 8) | ((uint32_t)src[6] << 16) | ((uint32_t)src[7] << 24)) & 255u;
            uint64_t want = b0 + b1 + w4;
            for (uint64_t i = 0; i < n; i++) want += (src[i] < 200) ? src[i] : 200;
            uint64_t got = fn(out, 64, src, n, cap);
            if (got != want || out[0] != (uint8_t)b0 || out[1] != (uint8_t)b1
                || out[4] != (uint8_t)w4 || out[5] != 0 || out[6] != 0 || out[7] != 0) {
                fprintf(stderr, "mismatch n=%llu cap=%llu got=%llu want=%llu\\n",
                        (unsigned long long)n, (unsigned long long)cap,
                        (unsigned long long)got, (unsigned long long)want);
                return 1;
            }
            checks++;
        }
    }
    printf("STACK_SUBJECT20_ORACLE_OK %d/%d\\n", checks, checks);
    return 0;
}
""")
    subprocess.run(["cc", "-O2", c_src, "-o", bin_p], check=True)
    r = subprocess.run([bin_p, f_code, str(top_off)], capture_output=True, text=True, check=True)
    assert "STACK_SUBJECT20_ORACLE_OK 25/25" in r.stdout, r.stdout + r.stderr
    return r.stdout.strip()


def _pack_stage20_arch(args):
    src_path, arch, out_o, out_proof = args
    prebuilt = os.environ.get("ODE_STAGE20_PREBUILT_DIR")
    if prebuilt:
        cand_o = os.path.join(prebuilt, f"s20_{arch}.o")
        cand_p = os.path.join(prebuilt, f"s20_{arch}.proof")
        if not os.path.isfile(cand_p):
            cand_p = os.path.join(prebuilt, f"s20_{arch}.o.proof")
        cand_b = os.path.join(prebuilt, f"s20_{arch}.src.b3")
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
            fn_name="v_verify_selfhost20_elf64",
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


def _build_stage20_mutants(is_x86, tmpdir, elf, bundle, certs, tbuf, expect, meta):
    """Build 22 targeted Stage-20 adversarial mutants; every single one MUST return 0."""
    muts = []
    fn_idx = 1  # top = v_stack_disp_mix
    fmeta = meta["fn_metas"][fn_idx]
    nodes, insns, sstates = fmeta["nodes"], fmeta["insns"], fmeta["sstates"]
    st_off, ss_off = meta["t_offs"][fn_idx]
    tbl_off = struct.unpack_from("<I", bundle, 16)[0]
    p_off = struct.unpack_from("<I", bundle, tbl_off + fn_idx * 64 + 20)[0]
    s_off = struct.unpack_from("<I", bundle, tbl_off + fn_idx * 64 + 28)[0]
    rows_off = struct.unpack_from("<I", bundle, p_off + 24)[0]
    td_off = struct.unpack_from("<I", tbuf, 8)[0] + fn_idx * 64

    def add_mut(name, m_elf=None, m_b=None, m_c=None, m_t=None, m_x=None):
        pf = pack_stage16_proof_container(
            bundle if m_b is None else bytes(m_b),
            certs if m_c is None else bytes(m_c),
            tbuf if m_t is None else bytes(m_t),
        )
        muts.append((name, elf if m_elf is None else bytes(m_elf), pf, expect if m_x is None else bytes(m_x), 0))

    # 1-3. Tight OOB by 1 byte on displaced loads & stores
    e1, b1, c1, t1, x1, _ = _build_stack_disp_subject(is_x86, tmpdir, allow_dummy_oob=True, pre_n_min=1)
    add_mut("disp_ldrb_oob_by_1", e1, b1, c1, t1, x1)
    e2, b2, c2, t2, x2, _ = _build_stack_disp_subject(is_x86, tmpdir, allow_dummy_oob=True, pre_n_min=7)
    add_mut("disp_ldr32_oob_by_1", e2, b2, c2, t2, x2)
    e3, b3, c3, t3, x3, _ = _build_stack_disp_subject(is_x86, tmpdir, allow_dummy_oob=True, pre_out_len=7)
    add_mut("disp_str32_oob_by_1", e3, b3, c3, t3, x3)

    # 4-5. Displaced store on ro buffer (`brw=0`) and trace laundering (`bp=1`)
    mt4, mx4 = bytearray(tbuf), bytearray(expect)
    struct.pack_into("<H", mt4, td_off + 32 + 6, 0)
    struct.pack_into("<H", mx4, 64 + 6, 0)
    add_mut("disp_str_ro_buf", m_t=mt4, m_x=mx4)

    mt5, mx5 = bytearray(tbuf), bytearray(expect)
    struct.pack_into("<H", mt5, td_off + 32 + 4, 1)
    struct.pack_into("<H", mx5, 64 + 4, 1)
    add_mut("disp_str_launder_bp", m_t=mt5, m_x=mx5)

    # Helper to locate first state executing `(op, disp_pred)`
    def find_state(op, pred=lambda imm, nd: True):
        for si, nd in enumerate(nodes):
            if nd["is_place"] == 0 and insns[nd["pc"]][0] == op and pred(insns[nd["pc"]][3], nd):
                return si
        raise AssertionError(f"no state found for op={op}")

    # 6-9. Displaced load/store cert & address trace mutants
    si_dldrb = find_state(OP_LDRB_MEM, lambda d, _: d > 0)
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_dldrb * 64 + 32, 0)
    add_mut("disp_ldrb_bad_cert0", m_b=mb)

    si_dldr32 = find_state(OP_LDR_U32_MEM, lambda d, _: d > 0)
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_dldr32 * 64 + 36, 0)
    add_mut("disp_ldr32_bad_cert1", m_b=mb)

    si_dstr32 = find_state(OP_STR_U32_MEM, lambda d, _: d > 0)
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_dstr32 * 64 + 36, 0)
    add_mut("disp_str32_bad_cert1", m_b=mb)

    si_dstrb = find_state(OP_STRB_MEM, lambda d, _: d > 0)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, st_off + si_dstrb * 16, 0)
    add_mut("disp_strb_non_trace_addr", m_t=mt)

    # 10-12. Missing sidecar & non-zero entry stack state
    mt = bytearray(tbuf); struct.pack_into("<I", mt, td_off + 28, 0)
    add_mut("stack_str_no_sidecar", m_t=mt)

    mt = bytearray(tbuf); struct.pack_into("<I", mt, ss_off, 1)
    add_mut("stack_entry_nonzero_sv", m_t=mt)

    mt = bytearray(tbuf); struct.pack_into("<I", mt, ss_off + 4, 1)
    add_mut("stack_entry_nonzero_spub", m_t=mt)

    # 13-17. OP_STACK_STR & OP_STACK_LDR trace laundering, empty slot, row & frame tampering
    k_cap = 3 if is_x86 else 5
    si_str_cap = find_state(OP_STACK_STR, lambda k, _: k == k_cap)
    succ_sc = nodes[si_str_cap]["succ0"]
    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, ss_off + succ_sc * 16 + 4, sstates[succ_sc][1] | (1 << k_cap))
    add_mut("stack_str_launder_spub", m_t=mt)

    si_ldr_cap = find_state(OP_STACK_LDR, lambda k, _: k == k_cap)
    succ_lc = nodes[si_ldr_cap]["succ0"]
    dst_lc = insns[nodes[si_ldr_cap]["pc"]][1]
    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, st_off + succ_lc * 16, fmeta["tstates"][succ_lc][0] | (1 << dst_lc))
    add_mut("stack_ldr_launder_pm", m_t=mt)

    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, ss_off + si_ldr_cap * 16, sstates[si_ldr_cap][0] & ~(1 << k_cap))
    add_mut("stack_ldr_uninit_slot", m_t=mt)

    mb = bytearray(bundle)
    srb_sc = s_off + rows_off + (sstates[succ_sc][2] + k_cap) * 512
    mb[srb_sc] ^= 1
    add_mut("stack_str_corrupt_slot_row", m_b=mb)

    k_other = 0 if is_x86 else 2
    mb = bytearray(bundle)
    srb_ot = s_off + rows_off + (sstates[succ_sc][2] + k_other) * 512
    mb[srb_ot] ^= 1
    add_mut("stack_str_corrupt_other_slot", m_b=mb)

    # 18-19. OP_CALL slot drop & OP_ADD_SP / RET live slot leak
    si_call = find_state(18)
    succ_call = nodes[si_call]["succ0"]
    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, ss_off + succ_call * 16, 0)
    add_mut("stack_call_drop_sv", m_t=mt)

    si_addsp = find_state(15)
    succ_addsp = nodes[si_addsp]["succ0"]
    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, ss_off + succ_addsp * 16, 1)
    add_mut("stack_add_sp_nonzero_sv", m_t=mt)

    # 20-22. Loop place stack join: subset drop, spub laundering, slot row tamper
    si_place_back = [si for si, nd in enumerate(nodes) if nd["is_place"] == 1][-1]
    hi_place = nodes[si_place_back]["succ0"]
    k_acc = 5 if is_x86 else 7
    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, ss_off + hi_place * 16, sstates[hi_place][0] | (1 << k_cap))
    add_mut("stack_place_drop_subset", m_t=mt)

    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, ss_off + hi_place * 16 + 4, sstates[hi_place][1] | (1 << k_acc))
    add_mut("stack_place_launder_spub", m_t=mt)

    mc = bytearray(certs)
    sp_off = sstates[si_place_back][3]
    out_off_acc = struct.unpack_from("<I", certs, sp_off + k_acc * 16 + 8)[0]
    mc[out_off_acc] ^= 1
    add_mut("stack_place_corrupt_srow", m_c=mc)

    # 23. Frame mask slot OOB / lr_slot collision
    mb = bytearray(bundle)
    fm_cur = nodes[si_str_cap]["frame_mask"]
    bad_fm = ((k_cap * 8) << 16) | (fm_cur & 0xFFFF)
    struct.pack_into("<I", mb, s_off + si_str_cap * 64 + 60, bad_fm)
    add_mut("stack_slot_oob_frame", m_b=mb)

    # 24. ELF .text byte tamper on displaced instruction
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    melf = bytearray(elf)
    melf[tsec["offset"] + tsec["size"] - 8] ^= 0x04
    add_mut("elf_text_tamper", m_elf=melf)
    return muts


class TestVerifierStage20(unittest.TestCase):
    def test_stage20_dual_isa_pack_and_native_audit(self):
        with tempfile.TemporaryDirectory() as td:
            # 1. Verify BOTH x86_64 and arm64 Stage-20 binaries with odeverify + verify2
            jobs = [
                (STAGE20_SRC, arch, os.path.join(td, f"s20_{arch}.o"), os.path.join(td, f"s20_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            if os.environ.get("ODE_STAGE20_PREBUILT_DIR"):
                results = [_pack_stage20_arch(j) for j in jobs]
            else:
                with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
                    results = list(ex.map(_pack_stage20_arch, jobs))
            outs = {}
            cids = {}
            for arch, out_o, res in results:
                self.assertEqual(res["verdict"], "shown", f"Stage 20 {arch} failed: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"], f"odeverify failed {arch}")
                self.assertTrue(res["verifiers"]["verify2"]["ok"], f"verify2 failed {arch}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE20_CONTRACT)
                self.assertTrue(os.path.isfile(out_o))
                outs[arch] = out_o
                cids[arch] = res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

            # 2. Verify verifier_stack_subject.ode directly on BOTH ISAs via Lean + Rust!
            for tgt in ("x86_64", "arm64"):
                subj_o = os.path.join(td, f"stack_subj_{tgt}.o")
                subj_p = os.path.join(td, f"stack_subj_{tgt}.proof")
                sr = ode_audit.pack_verified(
                    STACK_SUBJ_SRC, None, subj_o, subj_p,
                    fn_name="v_stack_disp_mix", target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(sr["verdict"], "shown", f"stack_subject {tgt} not shown: {sr}")
                self.assertEqual(sr["contract_b32"], EXPECTED_STACK_SUBJ_CONTRACT)

            host_arch = "x86_64" if IS_LINUX_X86 else ("arm64" if IS_MAC_ARM else None)
            if host_arch is None:
                self.skipTest("host platform is neither Linux x86-64 nor macOS arm64")

            # 3. Build all 10 positive dual-ISA ELF64 cases + 48 adversarial mutants
            cases = []
            host_stack_elf = None
            host_stack_sym = None
            for is_x86 in (1, 0):
                tag = "x86" if is_x86 else "a64"
                # (a) verifier_stack_subject.ode (stack spills across CALL, loop stack slot, disp=1,4 ldr/str, CSEL)
                elf, b, c, t, x, meta = _build_stack_disp_subject(is_x86, td)
                pf = pack_stage16_proof_container(b, c, t)
                cases.append((f"pos_stack_disp_{tag}", elf, pf, x, 1))
                if (is_x86 == 1 and IS_LINUX_X86) or (is_x86 == 0 and IS_MAC_ARM):
                    host_stack_elf = elf
                    host_stack_sym = meta["fn_entries"][1][0]["sym_name"]
                for mname, me, mp, mx, mwant in _build_stage20_mutants(is_x86, td, elf, b, c, t, x, meta):
                    cases.append((f"mut_{tag}_{mname}", me, mp, mx, mwant))

                # (b) Real production BLAKE3 hash_eq_ct.ode (ct_bytes_eq)
                elf_h, bh, ch, th, xh, _ = _build_hash_eq_ct_subject(is_x86, td)
                cases.append((f"pos_blake3_hash_eq_ct_{tag}", elf_h, pack_stage16_proof_container(bh, ch, th), xh, 1))

                # (c) Real RFC 1950 adler32_unified.ode (adler32)
                elf_a, ba, ca, ta, xa, _ = _build_adler32_subject(is_x86, td)
                cases.append((f"pos_rfc1950_adler32_{tag}", elf_a, pack_stage16_proof_container(ba, ca, ta), xa, 1))

                # (d) Stage-19 backward-compatibility regression (tbuf[td+28] == 0)
                elf19, pf19, x19, _, _ = _build_ct_write_subject(is_x86, td)
                cases.append((f"pos_stage19_ct_write_{tag}", elf19, pf19, x19, 1))

                # (e) Stage-18 regression (verifier_mini_farkas)
                elf18, pf18, x18, _, _ = _build_mini_verifier_subject19(is_x86, td)
                cases.append((f"pos_stage18_mini_farkas_{tag}", elf18, pf18, x18, 1))

            # 4. Run ALL 58 ELF64 audit cases natively on host silicon using verified Stage-20 binary!
            sym_s20 = f"ode_{EXPECTED_STAGE20_CONTRACT}"
            _run_native_cases(outs[host_arch], sym_s20, cases, td)
            print(f"STAGE20_NATIVE_CASES_OK {len(cases)}/{len(cases)} ({host_arch})")

            # 5. Execute real audited verifier_stack_subject.o live on host silicon!
            oracle_msg = _run_stack_subject_native_oracle(host_stack_elf, host_stack_sym, td)
            print(f"{oracle_msg} ({host_arch})")


if __name__ == "__main__":
    unittest.main()









