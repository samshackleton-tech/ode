#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 23 (`verifier_stage23.ode`).

Stage 23 (`v_verify_selfhost23_elf64`) composes Stages 14, 16, 21, and 22 by
BLAKE3 digest and delivers TRUE DUAL-ISA SELF-VERIFICATION (bootstrap):
  1. `expect[60] == 0` (whole-module mode): delegates verbatim to Stage 22
     (`s22.v_verify_selfhost22_elf64`) for full backwards compatibility.
  2. `expect[60] == 1` (closed-call-graph self-audit slice mode): lets Bob's
     compiled `s23_{x86_64,arm64}.o` binary directly audit real compiled
     Verifier-in-Ode closures inside `s23_{x86_64,arm64}.o` itself:
       - strict ELF64 header & section allowlist across the full binary,
       - strict `.symtab` binding accepting `STB_LOCAL` or `STB_GLOBAL`,
       - ascending pairwise-disjoint `.text` spans across slice `S`
         (`1 <= n_fns <= 16`, `fn_sz <= 512`),
       - full `.rela.text` closure (`v_slice_rela_closed23`): every reloc
         inside any function `fi` of `S` targets a strictly lower `cj < fi`
         also inside `S` with valid call `r_type`, zero escaping calls, and
         exact per-function call count,
       - full Stage 21/22 binary decode, symbolic CFG, Farkas arithmetic,
         memory/stack/callee-save, trace, and `ExpectedContract` verification.
  3. Live bootstrap on BOTH Linux x86-64 AND Apple Silicon (`MAP_JIT`):
     - `100.00%` dual-ISA self-decoding across all 414 functions of
       `s23_x86_64.o` and `s23_arm64.o`,
     - live self-verification (`s23(s23.o, proof, expect) == 1`) of real
       compiled verifier closures inside `s23.o` itself (`[h3, h4]`
       `v_elf_text_hdr_ok` [2 fns, real `.rela.text` call, `.u32`/`.u64`
       ELF loads, System V & AAPCS64 frames], Stage 23's own `h409`
       `v_expect23_bounds_ok`, Stage 23's own looping `h404`
       `v_slice_find_sym23`, and Stage 22's own `h339` `v_op_is_a_reg22`),
     - 15+ adversarial self-audit mutants all refused (`== 0`) on both ISAs.
"""

import concurrent.futures
import os
import shutil
import struct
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

from test_verifier_stage9 import _r_const, _r_var, _r_sub
from test_verifier_stage13 import _r_ge, _r_le, _run_native_cases
from test_verifier_stage14 import _m
from test_verifier_stage16 import (
    IS_LINUX_X86, IS_MAC_ARM,
    OP_AND_REG, OP_SHR_IMM,
    pack_stage16_proof_container,
    _buf_pre_facts,
)
from test_verifier_stage17 import OP_LDR_U32_MEM
from test_verifier_stage19 import build_expected_contract19
from test_verifier_stage20 import OP_STACK_STR, OP_STACK_LDR
from test_verifier_stage21 import (
    OP_LDR_U64_MEM, OP_PUSH_CS, OP_POP_CS, OP_LEA_SUM_DISP,
    _decode_x86_fn_s21, _scan_x86_elf_decode21,
)
from test_verifier_stage22 import (
    _decode_arm64_fn_s22, _scan_arm64_elf_decode22,
    build_stage22_module_bundle, _build_selfhost22_subject,
)

STAGE23_SRC = os.path.join(VER, "verifier_stage23.ode")
EXPECTED_STAGE23_CONTRACT = "zyym2bcz4yblaf3enyrkjh7eb6p5a3wkgal6nxdvjsoud7knjcpq"


def build_expected_contract23(
    is_x86, sym_name, n_args, clobber_mask, init_pub_mask, ret_pub_req,
    bufs, use_range_want, want_lo, want_hi, want_row, pre_facts, slice_mode=1,
):
    buf = bytearray(build_expected_contract19(
        is_x86, sym_name, n_args, clobber_mask, init_pub_mask, ret_pub_req,
        bufs, use_range_want, want_lo, want_hi, want_row, pre_facts,
    ))
    struct.pack_into("<I", buf, 60, slice_mode)
    return bytes(buf)


def _decode_s23_fn_insns(elf_bytes, sym_name, sym_to_fi, is_x86):
    """Decode one real function inside `s23_{x86_64,arm64}.o` into Stage 22 IR."""
    parsed = ode_audit.parse_elf64(elf_bytes)
    tsec = parsed["by_name"][".text"][0]
    text_data = elf_bytes[tsec["offset"]:tsec["offset"] + tsec["size"]]
    rela_secs = parsed["by_name"].get(".rela.text", [])
    rela_map = {}
    if rela_secs:
        rsec = rela_secs[0]
        rdata = elf_bytes[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for off in range(0, len(rdata), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rdata, off)
            rela_map[r_off] = (r_info >> 32, r_info & 0xFFFFFFFF, r_add)
    sym_by_name = {s["name"]: s for s in parsed["symbols"] if s["name"]}
    sym = sym_by_name[sym_name]
    code = text_data[sym["value"]:sym["value"] + sym["size"]]
    if is_x86:
        insns, _ = _decode_x86_fn_s21(code, sym["value"], rela_map, sym_to_fi)
        return insns
    relocs = {}
    for r_off, (r_sym, _r_typ, _r_add) in rela_map.items():
        if sym["value"] <= r_off < sym["value"] + sym["size"]:
            relocs[r_off - sym["value"]] = sym_to_fi[r_sym]
    return _decode_arm64_fn_s22(code, relocs)


def _analyze_decoded_fn(insns, callee_cms, is_x86):
    """Compute exact clobber mask and sidecar flags from decoded Stage 22 IR."""
    cm = 0
    uses_stack = False
    uses_cs = False
    uses_hi = False
    for op, a, b, imm in insns:
        if op == OP_PUSH_CS or op == OP_POP_CS:
            uses_cs = True
            if a < 16:
                cm |= (1 << a)
            continue
        if op == OP_STACK_STR:
            uses_stack = True
            if a >= 19:
                uses_hi = True
            continue
        if op == OP_STACK_LDR:
            uses_stack = True
            if a >= 19:
                uses_hi = True
            elif a < 16:
                cm |= (1 << a)
            continue
        if op == 18:  # OP_CALL
            cm |= 1 | callee_cms[imm]
            continue
        if op in (1, 2, 3, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 36):
            dst = (a & 15) if op == OP_LEA_SUM_DISP else a
            if dst >= 19:
                uses_hi = True
            elif dst < 16:
                cm |= (1 << dst)
        if not is_x86 and (a >= 19 or b >= 19):
            uses_hi = True
    return cm, uses_stack, uses_cs, uses_hi


def _sym_index_map(elf_bytes, sym_names):
    parsed = ode_audit.parse_elf64(elf_bytes)
    by_name = {s["name"]: idx for idx, s in enumerate(parsed["symbols"]) if s["name"]}
    return {by_name[nm]: fi for fi, nm in enumerate(sym_names)}


def _build_s23_self_elf_text_hdr(elf_bytes, is_x86):
    """Build live self-audit proof for 2-fn ELF closure `[h3, h4]` inside `s23.o`.

    - `h3`: `v_is_align_ok(a) -> [0, 1]`
    - `h4`: `v_elf_text_hdr_ok(elf, en, shoff, text_sh_idx) -> [0, 1]`
      (real `.rela.text` call to `h3`, `.u32` + `.u64` ELF loads, `shl 6`,
      System V `push/pop` on x86-64 and AAPCS64 `sub sp / str x30 / bl` on arm64!)
    """
    names = ["h3", "h4"]
    sym_to_fi = _sym_index_map(elf_bytes, names)
    e_reg, en_reg, sh_reg, ti_reg = (2, 3, 4, 5) if is_x86 else (1, 2, 3, 4)
    pub1 = _m(e_reg - 1)
    pub4 = _m(e_reg - 1, en_reg - 1, sh_reg - 1, ti_reg - 1)
    pre3 = [_r_ge(_r_var(e_reg), _r_const(0)), _r_le(_r_var(e_reg), _r_const((1 << 64) - 1))]
    pre4 = _buf_pre_facts(e_reg, en_reg) + [
        _r_ge(_r_var(en_reg), _r_const(0)), _r_le(_r_var(en_reg), _r_const(1048576)),
        _r_ge(_r_var(sh_reg), _r_const(0)), _r_le(_r_var(sh_reg), _r_const(1048576)),
        _r_ge(_r_var(ti_reg), _r_const(0)), _r_le(_r_var(ti_reg), _r_const(64)),
        # shoff + (text_sh_idx + 1) * 64 <= en  <==>  en - shoff - 64*text_sh_idx - 64 >= 0
        [-64] + [1 if k == en_reg else (-1 if k == sh_reg else (-64 if k == ti_reg else 0)) for k in range(1, 32)],
    ]
    bufs4 = [(e_reg, en_reg, 1, 0)]

    ins3 = _decode_s23_fn_insns(elf_bytes, "h3", sym_to_fi, is_x86)
    cm3, st3, cs3, hi3 = _analyze_decoded_fn(ins3, [], is_x86)
    sp3 = {
        "sym_name": "h3", "n_args": 1, "clobber_mask": cm3,
        "init_pub_mask": pub1, "ret_pub_req": 1, "bufs": [],
        "use_range_want": True, "want_lo": 0, "want_hi": 1,
        "pre_facts": pre3,
        "use_stack_sidecar": st3, "use_cs_sidecar": is_x86 == 1 and cs3,
        "use_hi_sidecar": is_x86 == 0 and hi3,
    }

    ins4 = _decode_s23_fn_insns(elf_bytes, "h4", sym_to_fi, is_x86)
    cm4, st4, cs4, hi4 = _analyze_decoded_fn(ins4, [cm3], is_x86)
    sp4 = {
        "sym_name": "h4", "n_args": 4, "clobber_mask": cm4,
        "init_pub_mask": pub4, "ret_pub_req": 1, "bufs": bufs4,
        "use_range_want": True, "want_lo": 0, "want_hi": 1,
        "pre_facts": pre4,
        "use_stack_sidecar": st4, "use_cs_sidecar": is_x86 == 1 and cs4,
        "use_hi_sidecar": is_x86 == 0 and hi4,
        "ldr32_buf_idx": {i: 0 for i, x in enumerate(ins4) if x[0] == OP_LDR_U32_MEM},
        "ldr64_buf_idx": {i: 0 for i, x in enumerate(ins4) if x[0] == OP_LDR_U64_MEM},
    }

    bundle, certs, tbuf, meta = build_stage22_module_bundle(elf_bytes, [sp3, sp4], is_x86)
    exp_cm = (cm4 & 511) if (is_x86 == 1 and cs4) else cm4
    expect = build_expected_contract23(
        is_x86, "h4", 4, exp_cm, pub4, 1, bufs4, 1, 0, 1, [0] * 32, pre4, slice_mode=1,
    )
    return bundle, certs, tbuf, expect, meta


def _build_s23_self_op_is_a_reg22(elf_bytes, is_x86):
    """Build live self-audit proof for Stage 22's OWN `h339` (`v_op_is_a_reg22`)."""
    sym_to_fi = _sym_index_map(elf_bytes, ["h339"])
    a0 = 2 if is_x86 else 1
    pub1 = _m(a0 - 1)
    pre1 = [_r_ge(_r_var(a0), _r_const(0)), _r_le(_r_var(a0), _r_const(63))]
    ins = _decode_s23_fn_insns(elf_bytes, "h339", sym_to_fi, is_x86)
    cm, st, cs, hi = _analyze_decoded_fn(ins, [], is_x86)
    sp = {
        "sym_name": "h339", "n_args": 1, "clobber_mask": cm,
        "init_pub_mask": pub1, "ret_pub_req": 1, "bufs": [],
        "use_range_want": True, "want_lo": 0, "want_hi": 1,
        "pre_facts": pre1,
        "use_stack_sidecar": st, "use_cs_sidecar": is_x86 == 1 and cs,
        "use_hi_sidecar": is_x86 == 0 and hi,
    }
    bundle, certs, tbuf, meta = build_stage22_module_bundle(elf_bytes, [sp], is_x86)
    exp_cm = (cm & 511) if (is_x86 == 1 and cs) else cm
    expect = build_expected_contract23(
        is_x86, "h339", 1, exp_cm, pub1, 1, [], 1, 0, 1, [0] * 32, pre1, slice_mode=1,
    )
    return bundle, certs, tbuf, expect, meta


def _build_s23_self_expect23_bounds(elf_bytes, is_x86):
    """Build live self-audit proof for Stage 23's OWN `h409` (`v_expect23_bounds_ok`)."""
    sym_to_fi = _sym_index_map(elf_bytes, ["h409"])
    b_reg, n_reg = (2, 3) if is_x86 else (1, 2)
    pub2 = _m(b_reg - 1, n_reg - 1)
    ins = _decode_s23_fn_insns(elf_bytes, "h409", sym_to_fi, is_x86)
    cm, use_st, use_cs, use_hi = _analyze_decoded_fn(ins, [], is_x86)
    pre = _buf_pre_facts(b_reg, n_reg) + [
        _r_ge(_r_var(n_reg), _r_const(0)), _r_le(_r_var(n_reg), _r_const(262144)),
    ]
    bufs = [(b_reg, n_reg, 1, 0)]
    sp = {
        "sym_name": "h409", "n_args": 2, "clobber_mask": cm,
        "init_pub_mask": pub2, "ret_pub_req": 1, "bufs": bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": 1,
        "pre_facts": pre,
        "use_stack_sidecar": use_st, "use_cs_sidecar": is_x86 == 1 and use_cs,
        "use_hi_sidecar": is_x86 == 0 and use_hi,
        "ldr32_buf_idx": {i: 0 for i, x in enumerate(ins) if x[0] == OP_LDR_U32_MEM},
    }
    bundle, certs, tbuf, meta = build_stage22_module_bundle(elf_bytes, [sp], is_x86)
    exp_cm = (cm & 511) if (is_x86 == 1 and use_cs) else cm
    expect = build_expected_contract23(
        is_x86, "h409", 2, exp_cm, pub2, 1, bufs, 1, 0, 1, [0] * 32, pre, slice_mode=1,
    )
    return bundle, certs, tbuf, expect, meta


def _build_s23_self_slice_find_sym(elf_bytes, is_x86):
    """Build live self-audit proof for Stage 23's OWN looping `h404` (`v_slice_find_sym23`)."""
    sym_to_fi = _sym_index_map(elf_bytes, ["h404"])
    b_reg, bn_reg, tbl_reg, lim_reg, sym_reg = (2, 3, 4, 5, 6) if is_x86 else (1, 2, 3, 4, 5)
    pub5 = _m(b_reg - 1, bn_reg - 1, tbl_reg - 1, lim_reg - 1, sym_reg - 1)
    ins = _decode_s23_fn_insns(elf_bytes, "h404", sym_to_fi, is_x86)
    cm, use_st, use_cs, use_hi = _analyze_decoded_fn(ins, [], is_x86)
    pre = _buf_pre_facts(b_reg, bn_reg) + [
        _r_ge(_r_var(bn_reg), _r_const(0)), _r_le(_r_var(bn_reg), _r_const(16777216)),
        _r_ge(_r_var(tbl_reg), _r_const(0)), _r_le(_r_var(tbl_reg), _r_const(16777216)),
        _r_ge(_r_var(lim_reg), _r_const(0)), _r_le(_r_var(lim_reg), _r_const(16)),
        _r_ge(_r_var(sym_reg), _r_const(0)), _r_le(_r_var(sym_reg), _r_const(4294967295)),
        _r_sub(_r_var(bn_reg), _r_var(tbl_reg)),
        # tbl_off + limit * 64 <= bn
        [0] + [1 if k == bn_reg else (-1 if k == tbl_reg else (-64 if k == lim_reg else 0)) for k in range(1, 32)],
    ]
    bufs = [(b_reg, bn_reg, 1, 0)]

    # Locate backward jump target (loop head) and loop counter register `i` (`i += 1`)
    back_jmps = [(i, x[3]) for i, x in enumerate(ins) if x[0] == 11 and x[3] < i]
    assert len(back_jmps) == 1, f"expected 1 loop back-edge in h404, got {back_jmps}"
    jmp_pc, head_pc = back_jmps[0]
    inc_pcs = [i for i in range(head_pc, jmp_pc) if ins[i][0] == 4 and ins[i][3] == 1]
    assert len(inc_pcs) == 1, f"expected 1 i+=1 in h404, got {inc_pcs}"
    i_reg = ins[inc_pcs[0]][1]

    def _build_places(_insns):
        i_var = _r_var(17)
        h_regs = [_r_var(k + 1) for k in range(16)]
        h_regs[i_reg] = i_var
        h_rv = pub5 | (1 << i_reg)
        invs = pre + [
            _r_ge(i_var, _r_const(0)),
            _r_sub(_r_var(lim_reg), i_var),
        ]
        meas = _r_sub(_r_var(lim_reg), i_var)
        def _subst(regs, _facts):
            return [_r_var(k) for k in range(1, 17)] + [regs[i_reg]]
        return {
            head_pc: {
                "n_vars": 17,
                "head_regs": h_regs,
                "head_rv": h_rv,
                "head_pm": h_rv,
                "invs": invs,
                "meas_row": meas,
                "subst_fn": _subst,
            }
        }

    sp = {
        "sym_name": "h404", "n_args": 5, "clobber_mask": cm,
        "init_pub_mask": pub5, "ret_pub_req": 1, "bufs": bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": 1,
        "pre_facts": pre,
        "use_stack_sidecar": use_st, "use_cs_sidecar": is_x86 == 1 and use_cs,
        "use_hi_sidecar": is_x86 == 0 and use_hi,
        "ldr32_buf_idx": {i: 0 for i, x in enumerate(ins) if x[0] == OP_LDR_U32_MEM},
        "build_places": _build_places,
    }
    bundle, certs, tbuf, meta = build_stage22_module_bundle(elf_bytes, [sp], is_x86)
    exp_cm = (cm & 511) if (is_x86 == 1 and use_cs) else cm
    expect = build_expected_contract23(
        is_x86, "h404", 5, exp_cm, pub5, 1, bufs, 1, 0, 1, [0] * 32, pre, slice_mode=1,
    )
    return bundle, certs, tbuf, expect, meta


def _build_stage23_slice_mutants(elf_bytes, bundle, certs, tbuf, expect, is_x86):
    """Build 15 targeted adversarial self-audit mutants on `[h3, h4]` in `s23.o`."""
    tag = "x86" if is_x86 else "a64"
    parsed = ode_audit.parse_elf64(elf_bytes)
    tsec = parsed["by_name"][".text"][0]
    rsec = parsed["by_name"][".rela.text"][0]
    sym_by_name = {s["name"]: (i, s) for i, s in enumerate(parsed["symbols"]) if s["name"]}
    top_sym_i, top_sym = sym_by_name["h4"]
    h0_sym_i, _ = sym_by_name["h0"]

    # Locate the `.rela.text` relocation inside `h4`
    rb = elf_bytes[rsec["offset"]:rsec["offset"] + rsec["size"]]
    top_rel_off = None
    for off in range(0, len(rb), 24):
        r_off, _r_info, _ = struct.unpack_from("<QQq", rb, off)
        if top_sym["value"] <= r_off < top_sym["value"] + top_sym["size"]:
            top_rel_off = rsec["offset"] + off
            break
    assert top_rel_off is not None, "no reloc found inside h4"

    tbl_off = struct.unpack_from("<I", bundle, 16)[0]
    muts = []

    def add_mut(name, m_elf=None, m_b=None, m_c=None, m_t=None, m_x=None):
        pf = pack_stage16_proof_container(
            bundle if m_b is None else bytes(m_b),
            certs if m_c is None else bytes(m_c),
            tbuf if m_t is None else bytes(m_t),
        )
        muts.append((f"{tag}_{name}", elf_bytes if m_elf is None else bytes(m_elf),
                     pf, expect if m_x is None else bytes(m_x), 0))

    # 1-2. Mode flag tampering (`slice_mode=0` on partial slice; invalid `slice_mode=2`)
    mx = bytearray(expect); struct.pack_into("<I", mx, 60, 0)
    add_mut("slice_mode0_rejects_partial", m_x=mx)
    mx = bytearray(expect); struct.pack_into("<I", mx, 60, 2)
    add_mut("slice_mode2_invalid", m_x=mx)

    # 3-6. Closed-call-graph `.rela.text` soundness attacks
    me = bytearray(elf_bytes)
    _, r_info, _ = struct.unpack_from("<QQq", me, top_rel_off)
    r_type = r_info & 0xFFFFFFFF
    # 3. Escaping call to `h0` outside slice `S`
    struct.pack_into("<Q", me, top_rel_off + 8, (h0_sym_i << 32) | r_type)
    add_mut("slice_escaping_call_h0", m_elf=me)
    # 4. Self-recursive cycle (`h341` calls `h341`, violating `cj < fi`)
    me = bytearray(elf_bytes)
    struct.pack_into("<Q", me, top_rel_off + 8, (top_sym_i << 32) | r_type)
    add_mut("slice_self_cycle_h341", m_elf=me)
    # 5. Wrong relocation `r_type` inside slice (`4->1` x86, `283->282` arm64)
    me = bytearray(elf_bytes)
    bad_rt = 1 if is_x86 else 282
    struct.pack_into("<Q", me, top_rel_off + 8, (r_info & ~0xFFFFFFFF) | bad_rt)
    add_mut("slice_bad_rtype", m_elf=me)
    # 6. Trailing `.rela.text` bytes (`rsz % 24 != 0`)
    me = bytearray(elf_bytes)
    shoff = struct.unpack_from("<Q", me, 40)[0]
    r_sh_off = shoff + rsec["idx"] * 64 + 32
    struct.pack_into("<Q", me, r_sh_off, rsec["size"] - 8)
    add_mut("slice_rela_size_mod24", m_elf=me)

    # 7-8. Full-ELF integrity & code tamper attacks on `s23.o`
    me = bytearray(elf_bytes)
    me[tsec["offset"] + top_sym["value"] + 8] ^= 0x01
    add_mut("slice_tamper_h341_code", m_elf=me)
    me = bytearray(elf_bytes)
    sym_sec = parsed["by_name"][".symtab"][0]
    sym_flags_off = shoff + sym_sec["idx"] * 64 + 8
    cur_flags = struct.unpack_from("<Q", me, sym_flags_off)[0]
    struct.pack_into("<Q", me, sym_flags_off, cur_flags | 0x4)  # SHF_EXECINSTR
    add_mut("slice_rogue_exec_section", m_elf=me)

    # 9-12. Slice descriptor disjointness, order, size, and symbol-binding attacks
    mb = bytearray(bundle)
    off0 = struct.unpack_from("<I", mb, tbl_off + 12)[0]
    struct.pack_into("<I", mb, tbl_off + 64 + 12, off0 + 4)
    add_mut("slice_overlapping_text", m_b=mb)
    mb = bytearray(bundle)
    d0 = bytes(mb[tbl_off:tbl_off + 64])
    d1 = bytes(mb[tbl_off + 64:tbl_off + 128])
    mb[tbl_off:tbl_off + 64] = d1
    mb[tbl_off + 64:tbl_off + 128] = d0
    add_mut("slice_non_ascending_text", m_b=mb)
    mb = bytearray(bundle)
    struct.pack_into("<I", mb, tbl_off + 64 + 16, 516)
    add_mut("slice_fn_sz_gt_512", m_b=mb)
    mb = bytearray(bundle)
    struct.pack_into("<I", mb, tbl_off + 64, h0_sym_i)
    add_mut("slice_wrong_sym_idx", m_b=mb)

    # 13-15. `ExpectedContract` header & bounds attacks in slice mode
    mx = bytearray(expect)
    e_no = struct.unpack_from("<I", mx, 44)[0]
    mx[e_no + 1] = ord("3")  # "h4" -> "h3"
    add_mut("slice_wrong_expect_sym", m_x=mx)
    mx = bytearray(expect); struct.pack_into("<I", mx, 8, 3)
    add_mut("slice_wrong_expect_nargs", m_x=mx)
    mx = bytearray(expect); struct.pack_into("<I", mx, 36, 0)
    add_mut("slice_wrong_expect_want_hi", m_x=mx)

    return muts


def _pack_stage23_arch(args):
    src_path, arch, out_o, out_proof = args
    prebuilt = os.environ.get("ODE_STAGE23_PREBUILT_DIR")
    if prebuilt:
        cand_o = os.path.join(prebuilt, f"s23_{arch}.o")
        cand_p = os.path.join(prebuilt, f"s23_{arch}.proof")
        cand_b = os.path.join(prebuilt, f"s23_{arch}.src.b3")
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
            fn_name="v_verify_selfhost23_elf64",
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


class TestVerifierStage23(unittest.TestCase):
    def test_stage23_dual_isa_pack_self_decode_and_live_self_verification(self):
        with tempfile.TemporaryDirectory() as td:
            # 1. Verify BOTH x86_64 and arm64 Stage-23 binaries with odeverify + verify2
            jobs = [
                (STAGE23_SRC, arch, os.path.join(td, f"s23_{arch}.o"), os.path.join(td, f"s23_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            if os.environ.get("ODE_STAGE23_PREBUILT_DIR"):
                results = [_pack_stage23_arch(j) for j in jobs]
            else:
                with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
                    results = list(ex.map(_pack_stage23_arch, jobs))
            outs, cids = {}, {}
            for arch, out_o, res in results:
                self.assertEqual(res["verdict"], "shown", f"Stage 23 {arch} failed: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"], f"odeverify failed {arch}")
                self.assertTrue(res["verifiers"]["verify2"]["ok"], f"verify2 failed {arch}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE23_CONTRACT)
                self.assertTrue(os.path.isfile(out_o))
                outs[arch] = out_o
                cids[arch] = res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

            # 2. 100.00% dual-ISA self-decoding across ALL functions of s23's OWN binaries!
            ok_x, tot_x, insns_x, miss_x = _scan_x86_elf_decode21(outs["x86_64"])
            self.assertEqual(miss_x, [], f"Stage 23 x86-64 self-decode misses: {miss_x[:10]}")
            self.assertEqual(ok_x, tot_x)
            self.assertGreaterEqual(tot_x, 405)
            print(f"STAGE23_X86_SELF_DECODE_OK {ok_x}/{tot_x} fns ({insns_x}/{insns_x} insns, 100.00%)")

            ok_a, tot_a, words_a, miss_a = _scan_arm64_elf_decode22(outs["arm64"])
            self.assertEqual(miss_a, [], f"Stage 23 arm64 self-decode misses: {miss_a[:10]}")
            self.assertEqual(ok_a, tot_a)
            self.assertGreaterEqual(tot_a, 405)
            print(f"STAGE23_ARM64_SELF_DECODE_OK {ok_a}/{tot_a} fns ({words_a}/{words_a} words, 100.00%)")

            host_arch = "x86_64" if IS_LINUX_X86 else ("arm64" if IS_MAC_ARM else None)
            if host_arch is None:
                self.skipTest("host platform is neither Linux x86-64 nor macOS arm64")

            # 3. TRUE SELF-VERIFICATION: feed `s23_{x86_64,arm64}.o` DIRECTLY into `s23`!
            cases = []
            for is_x86, arch in ((1, "x86_64"), (0, "arm64")):
                tag = "x86" if is_x86 else "a64"
                with open(outs[arch], "rb") as f:
                    s23_elf = f.read()

                # 3a. 2-function multi-call ELF verifier closure `[h3, h4]`
                b, c, t, x, _ = _build_s23_self_elf_text_hdr(s23_elf, is_x86)
                cases.append((f"self_verify_s23_h4_2fn_elf_hdr_{tag}",
                              s23_elf, pack_stage16_proof_container(b, c, t), x, 1))
                # 15 targeted adversarial mutants on `s23.o` slice `[h3, h4]`
                cases.extend(_build_stage23_slice_mutants(s23_elf, b, c, t, x, is_x86))

                # 3a2. Stage 22's OWN `h339` (`v_op_is_a_reg22`)
                b39, c39, t39, x39, _ = _build_s23_self_op_is_a_reg22(s23_elf, is_x86)
                cases.append((f"self_verify_s23_h339_op_a_reg_{tag}",
                              s23_elf, pack_stage16_proof_container(b39, c39, t39), x39, 1))

                # 3b. Stage 23's OWN `h409` (`v_expect23_bounds_ok`, 16 `.u32` loads)
                b9, c9, t9, x9, _ = _build_s23_self_expect23_bounds(s23_elf, is_x86)
                cases.append((f"self_verify_s23_own_h409_expect23_bounds_{tag}",
                              s23_elf, pack_stage16_proof_container(b9, c9, t9), x9, 1))

                # 3c. Stage 23's OWN looping `h404` (`v_slice_find_sym23`, loop + invariant)
                b4, c4, t4, x4, _ = _build_s23_self_slice_find_sym(s23_elf, is_x86)
                cases.append((f"self_verify_s23_own_h404_loop_find_sym_{tag}",
                              s23_elf, pack_stage16_proof_container(b4, c4, t4), x4, 1))

                # 3d. Whole-module backwards compatibility (`expect[60] == 0` -> Stage 22)
                e22, b22, c22, t22, x22, _ = _build_selfhost22_subject(is_x86, td)
                cases.append((f"pos_whole_s22_compat_{tag}",
                              e22, pack_stage16_proof_container(b22, c22, t22), x22, 1))

            # 4. Run compiled native `s23` (`v_verify_selfhost23_elf64`) on ALL cases!
            _run_native_cases(outs[host_arch], f"ode_{EXPECTED_STAGE23_CONTRACT}", cases, td)
            n_pos = sum(1 for *_, w in cases if w == 1)
            n_mut = sum(1 for *_, w in cases if w == 0)
            print(f"STAGE23_SELF_VERIFY_OK host={host_arch} pos={n_pos} muts_refused={n_mut} total={len(cases)}")


if __name__ == "__main__":
    unittest.main()
