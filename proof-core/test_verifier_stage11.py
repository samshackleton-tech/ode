#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 11 (`examples/verifier/verifier_stage11.ode`).

Verifies the 84-function end-to-end raw ELF64 `.o` x86-64 variable-length
machine-code verifier in 100% portable High-Level Ode (eliminating BOTH the
external ELF64 parser AND the external x86-64 decoder from Bob's reliance set):
  1. Packs and dual-verifies (`odeverify` + `ode-verify2`) on BOTH x86-64 and
     AArch64 with an identical nameless contract ID across architectures and
     100% executable `.text` coverage (84 functions, 0 hooks).
  2. Executes Stage 11 natively on the host CPU (x86-64 Linux ELF or Apple
     Silicon AArch64 `MAP_JIT`):
       - 4 real Ode C-ABI programs compiled to verbatim raw ELF64 `EM_X86_64`
         `.o` files on disk (`add3_plus7`, `guarded_sub_dead`, `max2`,
         `clamp_or_zero`);
       - 100%-domain raw-ELF self-verification proofs of EIGHT real functions
         inside Stage 11's OWN compiled `s11_x86_64.o` ELF64 file on disk
         (585 bytes, 160 real variable-length x86-64 instructions:
         `jcc8_cond_fn` [26 insns], `jcc32_cond_fn` [26 insns], `is_rex_rr_fn`
         [12 insns], `rr_op_fn` [26 insns], `is_rex_ri_fn` [8 insns],
         `shift_ri_op_fn` [10 insns], `alu_ri_op_fn` [18 insns], and
         `v_x86_to_s8_reg` [34 insns]);
       - 20 adversarial ELF64 header, W^X (both `.text` and `.shstrtab`),
         `SHF_ALLOC`, section-name, symbol-type/name, `SHT_REL` & `SHT_RELA`
         relocation (overlap & non-zero high 32 bits), mid-instruction jump
         target, trailing truncated byte, `rsp`-clobber, callee-saved
         `rbx`-clobber, raw-`.text` opcode flip, `n_insns` mismatch,
         `n_args != 8`, forged return postcondition, stale `RFLAGS` after
         `add`, forged dead-branch cert, and corrupted Farkas cert attacks
         (all 20 must be refused with return value 0).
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

import klin
import ode_audit
import prove
from test_verifier_stage9 import (
    DEAD,
    _build_farkas_cert,
    _enc_row95,
    _r_add,
    _r_const,
    _r_neg,
    _r_sub,
    _r_var,
    _to_klin,
)

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

EXPECTED_STAGE11_CONTRACT = "xvpxnve2vu6l37gnvuibj4y4f3c3kmdqxgzir3ua45va6mxquyua"

X86_TO_S8 = {0: 0, 7: 1, 6: 2, 2: 3, 1: 4, 8: 5, 9: 6, 10: 7}
JCC8_MAP = {0x72: 0, 0x73: 1, 0x76: 2, 0x77: 3, 0x74: 4, 0x75: 5}
JCC32_MAP = {0x82: 0, 0x83: 1, 0x86: 2, 0x87: 3, 0x84: 4, 0x85: 5}
RR_OP_MAP = {0x89: 2, 0x01: 3, 0x29: 5, 0x31: 7, 0x39: 8, 0x21: 14}
ALU_RI_MAP = {0: 4, 5: 6, 7: 9, 4: 15}


def _pack_stage11_arch(args):
    src_path, arch, obj, prf = args
    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_elf64_x86",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS,
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 11 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE11_CONTRACT, verifier="both",
    )
    return arch, obj, res


def _compile_x86_elf(src_txt, fn_name, workdir, stores=()):
    src_p = os.path.join(workdir, f"{fn_name}.ode")
    obj_p = os.path.join(workdir, f"{fn_name}.o")
    prf_p = os.path.join(workdir, f"{fn_name}.proof")
    with open(src_p, "w", encoding="utf-8") as f:
        f.write(src_txt)
    res = ode_audit.pack_verified(
        src_p, out_obj=obj_p, out_proof=prf_p,
        fn_name=fn_name, target="x86_64", c_abi=True, stores=stores, verifier="odeverify",
    )
    assert res["verdict"] == "shown", res
    with open(obj_p, "rb") as f:
        elf_bytes = f.read()
    return elf_bytes, res["symbol"]


def _locate_elf_sym_bytes(elf_bytes, sym_name=None, match_code=None):
    parsed = ode_audit.parse_elf64(elf_bytes)
    text_sec = parsed["by_name"][".text"][0]
    symtab_sec = next(s for s in parsed["sections"] if s["type"] == 2)
    text_body = bytes(text_sec["body"])
    for s in parsed["symbols"]:
        if s["type"] != 2 or s["shndx"] != text_sec["idx"]:
            continue
        if sym_name is not None and s["name"] != sym_name:
            continue
        sl = text_body[s["value"]:s["value"] + s["size"]]
        if match_code is not None and sl != match_code:
            continue
        return text_sec["idx"], symtab_sec["idx"], s["index"], s["name"], sl
    raise AssertionError(f"symbol not found in ELF (sym_name={sym_name!r})")


def _decode_x86_stream_to_s8(raw_code):
    """Decode raw variable-length x86-64 bytes to compact Stage-8 `(op, dst, src, imm)` records."""
    n = len(raw_code)
    assert 1 <= n <= 256
    raw_insns = []
    pc_to_idx = {}
    pc = 0
    while pc < n:
        pc_to_idx[pc] = len(raw_insns)
        b0 = raw_code[pc]
        if b0 == 0xC3:
            raw_insns.append((pc, 1, 12, 0, 0, 0))
            pc += 1
        elif b0 == 0x90:
            raw_insns.append((pc, 1, 13, 0, 0, 0))
            pc += 1
        elif b0 in JCC8_MAP:
            rel = raw_code[pc + 1]
            tgt = (pc + 2 + rel) if rel < 128 else (pc + 2 - (256 - rel))
            raw_insns.append((pc, 2, 10, JCC8_MAP[b0], 0, tgt))
            pc += 2
        elif b0 == 0xEB:
            rel = raw_code[pc + 1]
            tgt = (pc + 2 + rel) if rel < 128 else (pc + 2 - (256 - rel))
            raw_insns.append((pc, 2, 11, 0, 0, tgt))
            pc += 2
        elif b0 == 0xE9:
            rel = struct.unpack_from("<I", raw_code, pc + 1)[0]
            tgt = (pc + 5 + rel) if rel < (1 << 31) else (pc + 5 - ((1 << 32) - rel))
            raw_insns.append((pc, 5, 11, 0, 0, tgt))
            pc += 5
        elif b0 == 0x0F and raw_code[pc + 1] in JCC32_MAP:
            rel = struct.unpack_from("<I", raw_code, pc + 2)[0]
            tgt = (pc + 6 + rel) if rel < (1 << 31) else (pc + 6 - ((1 << 32) - rel))
            raw_insns.append((pc, 6, 10, JCC32_MAP[raw_code[pc + 1]], 0, tgt))
            pc += 6
        elif b0 in (0x48, 0x49, 0x4C, 0x4D):
            b1 = raw_code[pc + 1]
            mrm = raw_code[pc + 2]
            assert mrm >= 0xC0, f"non-register ModRM 0x{mrm:02x} at pc={pc}"
            dst = ((b0 & 1) << 3) | (mrm & 7)
            src = (((b0 >> 2) & 1) << 3) | ((mrm >> 3) & 7)
            ext = (mrm >> 3) & 7
            if b1 in RR_OP_MAP:
                raw_insns.append((pc, 3, RR_OP_MAP[b1], dst, src, 0))
                pc += 3
            elif b1 == 0x83 and b0 in (0x48, 0x49):
                raw_insns.append((pc, 4, ALU_RI_MAP[ext], dst, 0, raw_code[pc + 3]))
                pc += 4
            elif b1 == 0xC7 and b0 in (0x48, 0x49) and ext == 0:
                imm = struct.unpack_from("<I", raw_code, pc + 3)[0]
                raw_insns.append((pc, 7, 1, dst, 0, imm))
                pc += 7
            elif b1 == 0x81 and b0 in (0x48, 0x49):
                imm = struct.unpack_from("<I", raw_code, pc + 3)[0]
                raw_insns.append((pc, 7, ALU_RI_MAP[ext], dst, 0, imm))
                pc += 7
            else:
                raise AssertionError(f"unsupported REX op 0x{b0:02x} 0x{b1:02x} at pc={pc}")
        else:
            raise AssertionError(f"unsupported x86-64 opcode 0x{b0:02x} at pc={pc}")
    assert pc == n

    s8_insns = []
    for _pc, _l, op, dst, src, imm in raw_insns:
        if op in (1, 4, 6, 9):
            s8_insns.append((op, X86_TO_S8[dst], 0, imm))
        elif op in (2, 3, 5, 8):
            s8_insns.append((op, X86_TO_S8[dst], X86_TO_S8[src], 0))
        elif op == 13:
            s8_insns.append((2, 0, 0, 0))
        elif op == 10:
            s8_insns.append((10, dst, 0, pc_to_idx[imm]))
        elif op == 11:
            s8_insns.append((11, 0, 0, pc_to_idx[imm]))
        elif op == 12:
            s8_insns.append((12, 0, 0, 0))
        else:
            raise AssertionError(f"unsupported Stage-8 op {op}")
    return s8_insns, raw_insns


def _shift_caller_row(row):
    """Shift caller lanes `v1..v6` -> SysV AMD64 argument lanes `v2..v7` (`rdi..r9`), leaving `v1` (`rax`) free."""
    out = [row[0], 0] + list(row[1:31])
    return out[:32]


def build_stage11_bundle(elf_bytes, text_sh_idx, symtab_sh_idx, sym_idx, sym_name, raw_code, caller_pre_facts, caller_want_row):
    """Build Stage 11 `(elf, bundle, certs, meta)` directly from raw ELF64 x86-64 `.o` bytes."""
    insns, raw_insns = _decode_x86_stream_to_s8(raw_code)
    n_insns = len(insns)
    pre_facts = [_shift_caller_row(f) for f in caller_pre_facts]
    want_row = _shift_caller_row(caller_want_row)

    row_pool = []
    certs_buf = bytearray(16)

    def alloc_rows(rlist):
        idx = len(row_pool)
        row_pool.extend(rlist)
        return idx

    def add_cert(facts, goal_row):
        off = len(certs_buf)
        certs_buf.extend(_build_farkas_cert(facts, goal_row))
        return off

    def jcc_guard(cond, side, fa, fb):
        if cond == 0:
            return (_r_sub(fb, fa) if side == 0 else _r_sub(fa, fb)), (1 if side == 0 else 0)
        if cond == 1:
            return (_r_sub(fa, fb) if side == 0 else _r_sub(fb, fa)), (0 if side == 0 else 1)
        if cond == 2:
            return (_r_sub(fb, fa) if side == 0 else _r_sub(fa, fb)), (0 if side == 0 else 1)
        if cond == 3:
            return (_r_sub(fa, fb) if side == 0 else _r_sub(fb, fa)), (1 if side == 0 else 0)
        return None, 0

    def can_refute(facts, goal_row):
        if goal_row[0] < 0 and all(x == 0 for x in goal_row[1:32]):
            return True
        sys_lin = [klin.Facts.norm(_to_klin(f)) for f in facts] + [klin.Facts.norm(_to_klin(goal_row))]
        return prove.refutation(sys_lin, seed=-1) is not None

    alloc_rows([_r_const(0)])
    # Stage 11 enforces `n_args == 8`: every register rax..r10 starts as a distinct unconstrained v1..v8.
    init_regs = [_r_var(i + 1) for i in range(8)]
    init_reg_row = alloc_rows(init_regs)
    init_fact_row = alloc_rows(pre_facts)
    state_recs = []
    work = [{
        "pc": 0, "regs": init_regs, "reg_row": init_reg_row,
        "facts": list(pre_facts), "fact_row": init_fact_row,
        "flags": None, "flag_row": 0, "flag_valid": 0,
    }]
    si = 0
    while si < len(work):
        st = work[si]
        op, dst, src, imm = insns[st["pc"]]
        hdr = {
            "pc": st["pc"], "n_facts": len(st["facts"]), "reg_row": st["reg_row"],
            "flag_row": st["flag_row"], "fact_row": st["fact_row"],
            "flag_valid": st["flag_valid"],
            "succ0": 0, "succ1": 0, "cert0": 0, "cert1": 0,
        }
        if op in (1, 2, 3, 4, 5, 6):
            nregs = [list(r) for r in st["regs"]]
            if op == 1:
                nregs[dst] = _r_const(imm)
            elif op == 2:
                nregs[dst] = list(st["regs"][src])
            elif op == 3:
                nregs[dst] = _r_add(st["regs"][dst], st["regs"][src])
            elif op == 4:
                nregs[dst] = _r_add(st["regs"][dst], _r_const(imm))
            elif op == 5:
                nregs[dst] = _r_sub(st["regs"][dst], st["regs"][src])
            else:
                nregs[dst] = _r_sub(st["regs"][dst], _r_const(imm))
            if op in (3, 4, 5, 6):
                lo_g = _r_neg(nregs[dst]); lo_g[0] -= 1
                hi_g = list(nregs[dst]); hi_g[0] -= (1 << 64)
                hdr["cert0"] = add_cert(st["facts"], lo_g)
                hdr["cert1"] = add_cert(st["facts"], hi_g)
            s_rrow = alloc_rows(nregs)
            hdr["succ0"] = len(work)
            clobbers_flags = op in (3, 4, 5, 6)
            work.append({
                "pc": st["pc"] + 1, "regs": nregs, "reg_row": s_rrow,
                "facts": st["facts"], "fact_row": st["fact_row"],
                "flags": None if clobbers_flags else st["flags"],
                "flag_row": 0 if clobbers_flags else st["flag_row"],
                "flag_valid": 0 if clobbers_flags else st["flag_valid"],
            })
        elif op in (8, 9):
            fa = list(st["regs"][dst])
            fb = list(st["regs"][src]) if op == 8 else _r_const(imm)
            frow = alloc_rows([fa, fb])
            hdr["succ0"] = len(work)
            work.append({
                "pc": st["pc"] + 1, "regs": st["regs"], "reg_row": st["reg_row"],
                "facts": st["facts"], "fact_row": st["fact_row"],
                "flags": (fa, fb), "flag_row": frow, "flag_valid": 1,
            })
        elif op == 10:
            fa, fb = st["flags"]
            for side in (0, 1):
                exp_pc = imm if side == 0 else st["pc"] + 1
                if dst in (4, 5):
                    is_eq = (dst == 4 and side == 0) or (dst == 5 and side == 1)
                    if is_eq:
                        r_ge = _r_sub(fa, fb)
                        r_le = _r_sub(fb, fa)
                        if can_refute(st["facts"], r_ge):
                            hdr[f"succ{side}"] = DEAD
                            hdr[f"cert{side}"] = add_cert(st["facts"], r_ge)
                        elif can_refute(st["facts"], r_le):
                            hdr[f"succ{side}"] = DEAD
                            hdr[f"cert{side}"] = add_cert(st["facts"], r_le)
                        else:
                            nfacts = list(st["facts"]) + [r_ge, r_le]
                            nfrow = alloc_rows(nfacts)
                            hdr[f"succ{side}"] = len(work)
                            work.append({
                                "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                                "facts": nfacts, "fact_row": nfrow,
                                "flags": None, "flag_row": 0, "flag_valid": 0,
                            })
                    else:
                        g_lt = _r_sub(fb, fa); g_lt[0] -= 1
                        g_gt = _r_sub(fa, fb); g_gt[0] -= 1
                        if can_refute(st["facts"], g_lt) and can_refute(st["facts"], g_gt):
                            c_lt = add_cert(st["facts"], g_lt)
                            c_gt = add_cert(st["facts"], g_gt)
                            pair_off = len(certs_buf)
                            certs_buf.extend(struct.pack("<4I", c_lt, c_gt, 0, 0))
                            hdr[f"succ{side}"] = DEAD
                            hdr[f"cert{side}"] = pair_off
                        else:
                            hdr[f"succ{side}"] = len(work)
                            work.append({
                                "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                                "facts": st["facts"], "fact_row": st["fact_row"],
                                "flags": None, "flag_row": 0, "flag_valid": 0,
                            })
                else:
                    g, bias = jcc_guard(dst, side, fa, fb)
                    g = list(g)
                    g[0] -= bias
                    if can_refute(st["facts"], g):
                        hdr[f"succ{side}"] = DEAD
                        hdr[f"cert{side}"] = add_cert(st["facts"], g)
                    else:
                        nfacts = list(st["facts"]) + [g]
                        nfrow = alloc_rows(nfacts)
                        hdr[f"succ{side}"] = len(work)
                        work.append({
                            "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                            "facts": nfacts, "fact_row": nfrow,
                            "flags": None, "flag_row": 0, "flag_valid": 0,
                        })
        elif op == 11:
            hdr["succ0"] = len(work)
            work.append({
                "pc": imm, "regs": st["regs"], "reg_row": st["reg_row"],
                "facts": st["facts"], "fact_row": st["fact_row"],
                "flags": None, "flag_row": 0, "flag_valid": 0,
            })
        elif op == 12:
            g0 = _r_sub(want_row, st["regs"][0]); g0[0] -= 1
            g1 = _r_sub(st["regs"][0], want_row); g1[0] -= 1
            hdr["cert0"] = add_cert(st["facts"], g0)
            hdr["cert1"] = add_cert(st["facts"], g1)
        state_recs.append(hdr)
        si += 1

    n_states = len(state_recs)
    want_off = 32 + n_insns * 16
    pre_off = want_off + 512
    rows_off = n_states * 64
    prog_buf = bytearray(pre_off + len(pre_facts) * 512)
    struct.pack_into("<8I", prog_buf, 0, n_insns, 8, len(pre_facts), n_states, want_off, pre_off, rows_off, 0)
    for i, (op, dst, src, imm) in enumerate(insns):
        struct.pack_into("<4I", prog_buf, 32 + i * 16, op, dst, src, imm)
    prog_buf[want_off:want_off + 512] = _enc_row95(want_row)
    for i, f in enumerate(pre_facts):
        prog_buf[pre_off + i * 512:pre_off + (i + 1) * 512] = _enc_row95(f)

    states_buf = bytearray(rows_off + len(row_pool) * 512)
    for i, h in enumerate(state_recs):
        struct.pack_into(
            "<10I", states_buf, i * 64,
            h["pc"], h["n_facts"], h["reg_row"], h["flag_row"], h["fact_row"],
            h["flag_valid"], h["succ0"], h["succ1"], h["cert0"], h["cert1"],
        )
    for i, rv in enumerate(row_pool):
        states_buf[rows_off + i * 512:rows_off + (i + 1) * 512] = _enc_row95(rv)

    name_b = sym_name.encode("ascii")
    assert 1 <= len(name_b) <= 64
    prog_off = 96
    prog_len = len(prog_buf)
    states_off = ((prog_off + prog_len + 15) // 16) * 16
    states_len = len(states_buf)
    bundle = bytearray(states_off + states_len)
    struct.pack_into(
        "<8I", bundle, 0,
        prog_off, prog_len, states_off, states_len,
        text_sh_idx, symtab_sh_idx, sym_idx, len(name_b),
    )
    bundle[32:32 + len(name_b)] = name_b
    bundle[prog_off:prog_off + prog_len] = prog_buf
    bundle[states_off:states_off + states_len] = states_buf
    return elf_bytes, bytes(bundle), bytes(certs_buf), {
        "prog_off": prog_off,
        "states_off": states_off,
        "n_insns": n_insns,
        "raw_insns": raw_insns,
        "text_sh_idx": text_sh_idx,
        "symtab_sh_idx": symtab_sh_idx,
        "sym_idx": sym_idx,
        "sym_name": sym_name,
    }


def _r_eq(lane, val):
    a = [0] * 32; a[0] = -val; a[lane] = 1
    b = [0] * 32; b[0] = val; b[lane] = -1
    return [a, b]


def _r_rng(lane, lo, hi):
    a = [0] * 32; a[0] = -lo; a[lane] = 1
    b = [0] * 32; b[0] = hi; b[lane] = -1
    return [a, b]


@unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
class VerifierStage11Tests(unittest.TestCase):
    def test_stage11_raw_elf64_x86_verifier_dual_and_native(self):
        src_path = os.path.join(VER, "verifier_stage11.ode")
        self.assertTrue(os.path.isfile(src_path))
        with tempfile.TemporaryDirectory(prefix="ode_s11_") as d:
            objs, syms, contract_ids = {}, {}, {}
            tasks = [
                (src_path, arch, os.path.join(d, f"s11_{arch}.o"), os.path.join(d, f"s11_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                for arch, obj, res in pool.map(_pack_stage11_arch, tasks):
                    self.assertEqual(res["verdict"], "shown", f"Stage 11 pack failed on {arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_STAGE11_CONTRACT)
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res["verifiers"]["verify2"]["ok"])
                    self.assertEqual(res["coverage"]["functions"], 84)
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    objs[arch] = obj
                    syms[arch] = res["symbol"]
                    contract_ids[arch] = res["contract_b32"]
            self.assertEqual(contract_ids["x86_64"], contract_ids["arm64"])

            # ---- 1. Real Ode C-ABI programs compiled to verbatim raw ELF64 x86-64 `.o` files ----
            cases = []
            bundles = {}

            add3_src = """\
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
"""
            eb, sym_nm = _compile_x86_elf(add3_src, "add3_plus7", d)
            ti, sti, si, snm, raw = _locate_elf_sym_bytes(eb, sym_name=sym_nm)
            b_add = build_stage11_bundle(
                eb, ti, sti, si, snm, raw,
                _r_rng(1, 0, 10**9) + _r_rng(2, 0, 10**9) + _r_rng(3, 0, 10**9),
                [7, 1, 1, 1] + [0] * 28,
            )
            bundles["add3_plus7"] = b_add
            cases.append(("real_x86_elf_add3_plus7", b_add[0], b_add[1], b_add[2], 1))

            gsub_src = """\
fn guarded_sub_dead(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000, b <= a
    returns a - b
    trace depends on a, b
    stack 0
{
    if a < b { return 999 }
    return a - b
}
"""
            eb, sym_nm = _compile_x86_elf(gsub_src, "guarded_sub_dead", d)
            ti, sti, si, snm, raw = _locate_elf_sym_bytes(eb, sym_name=sym_nm)
            b_gsub = build_stage11_bundle(
                eb, ti, sti, si, snm, raw,
                _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + [[0, 1, -1] + [0] * 29],
                [0, 1, -1] + [0] * 29,
            )
            bundles["guarded_sub_dead"] = b_gsub
            cases.append(("real_x86_elf_guarded_sub_dead", b_gsub[0], b_gsub[1], b_gsub[2], 1))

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
            eb, sym_nm = _compile_x86_elf(max2_src, "max2", d)
            ti, sti, si, snm, raw = _locate_elf_sym_bytes(eb, sym_name=sym_nm)
            for lbl, pf, wr in [
                ("real_x86_elf_max2_lt", _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + [[-1, -1, 1] + [0] * 29], [0, 0, 1] + [0] * 29),
                ("real_x86_elf_max2_ge", _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + [[0, 1, -1] + [0] * 29], [0, 1, 0] + [0] * 29),
            ]:
                bm = build_stage11_bundle(eb, ti, sti, si, snm, raw, pf, wr)
                cases.append((lbl, bm[0], bm[1], bm[2], 1))

            clamp_src = """\
fn clamp_or_zero(x: number) -> u64
    requires x <= 1000
    returns if x < 10 then 0 else if x > 100 then 100 else x
    trace depends on x
    stack 0
{
    if x < 10 { return 0 }
    if x > 100 { return 100 }
    return x
}
"""
            eb, sym_nm = _compile_x86_elf(clamp_src, "clamp_or_zero", d)
            ti, sti, si, snm, raw = _locate_elf_sym_bytes(eb, sym_name=sym_nm)
            for lbl, pf, wr in [
                ("real_x86_elf_clamp_lo", _r_rng(1, 0, 9), [0] * 32),
                ("real_x86_elf_clamp_mid", _r_rng(1, 10, 100), [0, 1] + [0] * 30),
                ("real_x86_elf_clamp_hi", _r_rng(1, 101, 1000), [100] + [0] * 31),
            ]:
                bc = build_stage11_bundle(eb, ti, sti, si, snm, raw, pf, wr)
                cases.append((lbl, bc[0], bc[1], bc[2], 1))

            # ---- 2. SELF-VERIFICATION OF 8 REAL FUNCTIONS INSIDE STAGE 11'S OWN `s11_x86_64.o` ----
            # Covers 100% of the input domains of 8 real functions (585 B, 160 real variable-length
            # x86-64 instructions!) sliced straight out of Stage 11's OWN compiled ELF64 binary on disk:
            #   7 decoder helpers from `verifier_x86_decode_reference.ode` + `v_x86_to_s8_reg` itself!
            with open(objs["x86_64"], "rb") as f:
                s11_elf = f.read()

            parsed_s11 = ode_audit.parse_elf64(s11_elf)
            s11_text = parsed_s11["by_name"][".text"][0]
            s11_symtab = next(s for s in parsed_s11["sections"] if s["type"] == 2)
            s11_tb = bytes(s11_text["body"])

            def _find_self_fn(expected_len, head_bytes):
                hits = []
                for s in parsed_s11["symbols"]:
                    if s["type"] != 2 or s["shndx"] != s11_text["idx"]:
                        continue
                    sl = s11_tb[s["value"]:s["value"] + s["size"]]
                    if len(sl) == expected_len and sl.startswith(head_bytes):
                        hits.append((s11_text["idx"], s11_symtab["idx"], s["index"], s["name"], sl))
                self.assertEqual(len(hits), 1, f"expected unique match for len={expected_len} head={head_bytes.hex()}, got {len(hits)}")
                return hits[0]

            def _cover_u8_table(tag, expected_len, head_bytes, table_dict, default_val, max_in=255):
                ti, sti, si, snm, raw = _find_self_fn(expected_len, head_bytes)
                keys = sorted(table_dict.keys())
                first_bundle = None
                # Exact equality proof for every matched key
                for k in keys:
                    bm = build_stage11_bundle(s11_elf, ti, sti, si, snm, raw, _r_eq(1, k), [table_dict[k]] + [0] * 31)
                    if first_bundle is None:
                        first_bundle = bm
                    cases.append((f"self_x86_{tag}_eq{k}", bm[0], bm[1], bm[2], 1))
                # Contiguous intervals covering every remaining value in `0..max_in` (100% domain coverage!)
                lo = 0
                for k in keys:
                    if lo <= k - 1:
                        bm = build_stage11_bundle(s11_elf, ti, sti, si, snm, raw, _r_rng(1, lo, k - 1), [default_val] + [0] * 31)
                        cases.append((f"self_x86_{tag}_rng_{lo}_{k - 1}", bm[0], bm[1], bm[2], 1))
                    lo = k + 1
                if lo <= max_in:
                    bm = build_stage11_bundle(s11_elf, ti, sti, si, snm, raw, _r_rng(1, lo, max_in), [default_val] + [0] * 31)
                    cases.append((f"self_x86_{tag}_rng_{lo}_{max_in}", bm[0], bm[1], bm[2], 1))
                return raw, first_bundle

            self_total_bytes = 0
            self_total_insns = 0
            r_jcc8, self_jcc8 = _cover_u8_table("jcc8", 92, bytes.fromhex("4883ff727508"), {114: 0, 115: 1, 116: 4, 117: 5, 118: 2, 119: 3}, 6, 255)
            r_jcc32, _ = _cover_u8_table("jcc32", 110, bytes.fromhex("4881ff82000000"), {130: 0, 131: 1, 132: 4, 133: 5, 134: 2, 135: 3}, 6, 255)
            r_rexrr, _ = _cover_u8_table("rexrr", 40, bytes.fromhex("4883ff487412"), {72: 1, 73: 1, 76: 1, 77: 1}, 0, 255)
            r_rrop, _ = _cover_u8_table("rrop", 95, bytes.fromhex("4881ff89000000"), {1: 3, 33: 14, 41: 5, 49: 7, 57: 8, 137: 2}, 0, 255)
            r_rexri, _ = _cover_u8_table("rexri", 28, bytes.fromhex("4883ff487406"), {72: 1, 73: 1}, 0, 255)
            r_shri, _ = _cover_u8_table("shri", 36, bytes.fromhex("4883ff047508"), {4: 16, 5: 17}, 0, 7)
            r_aluri, _ = _cover_u8_table("aluri", 64, bytes.fromhex("4883ff00750848c7c004"), {0: 4, 4: 15, 5: 6, 7: 9}, 0, 7)
            r_regmap, _ = _cover_u8_table("regmap", 120, bytes.fromhex("4883ff00750848c7c000"), {0: 0, 1: 4, 2: 3, 6: 2, 7: 1, 8: 5, 9: 6, 10: 7}, 8, 15)
            for rb in (r_jcc8, r_jcc32, r_rexrr, r_rrop, r_rexri, r_shri, r_aluri, r_regmap):
                self_total_bytes += len(rb)
                self_total_insns += len(_decode_x86_stream_to_s8(rb)[0])
            self.assertEqual(self_total_bytes, 585)
            self.assertEqual(self_total_insns, 160)

            # ---- 3. 16 Adversarial Attacks (ALL 16 MUST return 0!) ----
            eb_add, bb_add, cb_add, meta_add = bundles["add3_plus7"]
            parsed_add = ode_audit.parse_elf64(eb_add)
            e_shoff = struct.unpack_from("<Q", eb_add, 40)[0]
            text_sec = parsed_add["by_name"][".text"][0]
            shstr_sec = parsed_add["sections"][parsed_add["shstrndx"]]
            symtab_sec = parsed_add["sections"][meta_add["symtab_sh_idx"]]

            # Attack 1: Wrong e_machine (EM_AARCH64=183 instead of EM_X86_64=62)
            e1 = bytearray(eb_add)
            struct.pack_into("<H", e1, 18, 183)
            cases.append(("atk01_wrong_e_machine_arm64", bytes(e1), bb_add, cb_add, 0))

            # Attack 2: W^X violation — mark `.text` writable (`SHF_WRITE | SHF_EXECINSTR`)
            e2 = bytearray(eb_add)
            struct.pack_into("<Q", e2, e_shoff + text_sec["idx"] * 64 + 8, text_sec["flags"] | 1)
            cases.append(("atk02_wx_violation_text", bytes(e2), bb_add, cb_add, 0))

            # Attack 3: Spoofed `.text` section name (`.txxt`)
            e3 = bytearray(eb_add)
            nm_at = shstr_sec["offset"] + text_sec["sh_name"]
            e3[nm_at:nm_at + 5] = b".txxt"
            cases.append(("atk03_spoofed_text_name", bytes(e3), bb_add, cb_add, 0))

            # Attack 4: Symbol name mismatch in bundle
            b4 = bytearray(bb_add)
            b4[32 + 5] ^= 1
            cases.append(("atk04_sym_name_mismatch", eb_add, bytes(b4), cb_add, 0))

            # Attack 5: Wrong symbol st_type (`STT_OBJECT=1` instead of `STT_FUNC=2`)
            e5 = bytearray(eb_add)
            sym_at = symtab_sec["offset"] + meta_add["sym_idx"] * 24
            e5[sym_at + 4] = (e5[sym_at + 4] & 0xF0) | 1
            cases.append(("atk05_sym_wrong_st_type", bytes(e5), bb_add, cb_add, 0))

            # Attack 6: Inject overlapping `.rela.text` relocation into `jcc8_cond_fn` inside `s11_x86_64.o`
            eb_s, bb_s, cb_s, meta_s = self_jcc8
            parsed_s = ode_audit.parse_elf64(eb_s)
            rela_s = parsed_s["by_name"][".rela.text"][0]
            jcc8_sym = parsed_s["symbols"][meta_s["sym_idx"]]
            e6 = bytearray(eb_s)
            struct.pack_into("<Q", e6, rela_s["offset"], jcc8_sym["value"])
            cases.append(("atk06_injected_rela_overlap", bytes(e6), bb_s, cb_s, 0))

            # Attack 7: Mid-instruction jump target attack! Patch `jae` rel8 in `guarded_sub_dead`
            # from +8 (landing cleanly at insn offset 13) to +9 (landing mid-instruction at byte 14)!
            eb_gs, bb_gs, cb_gs, meta_gs = bundles["guarded_sub_dead"]
            parsed_gs = ode_audit.parse_elf64(eb_gs)
            gs_text = parsed_gs["by_name"][".text"][0]
            e7 = bytearray(eb_gs)
            jcc_pc = next(pc for pc, _l, op, *_ in meta_gs["raw_insns"] if op == 10)
            e7[gs_text["offset"] + jcc_pc + 1] += 1  # target lands inside 3-byte `mov rax, rdi`!
            cases.append(("atk07_mid_instruction_jump", bytes(e7), bb_gs, cb_gs, 0))

            # Attack 8: Truncated trailing byte (`st_size` shortened by 1 inside multi-byte instruction)
            e8 = bytearray(eb_add)
            sym_at_a = symtab_sec["offset"] + meta_add["sym_idx"] * 24
            struct.pack_into("<Q", e8, sym_at_a + 16, text_sec["size"] - 2)
            cases.append(("atk08_truncated_trailing_byte", bytes(e8), bb_add, cb_add, 0))

            # Attack 9: `rsp`-clobbering instruction (`48 83 c4 08` = `add rsp, 8`) patched into `.text`
            e9 = bytearray(eb_add)
            # Patch 4-byte `48 83 c0 07` (`add rax, 7`) -> `48 83 c4 07` (`add rsp, 7`)!
            add_imm_pc = next(pc for pc, l, op, *_ in meta_add["raw_insns"] if op == 4 and l == 4)
            e9[text_sec["offset"] + add_imm_pc + 2] = 0xC4
            cases.append(("atk09_rsp_clobber_refused", bytes(e9), bb_add, cb_add, 0))

            # Attack 10: Callee-saved `rbx`-clobbering instruction (`add rbx, 7` = `48 83 c3 07`)!
            e10 = bytearray(eb_add)
            e10[text_sec["offset"] + add_imm_pc + 2] = 0xC3
            cases.append(("atk10_callee_saved_rbx_refused", bytes(e10), bb_add, cb_add, 0))

            # Attack 11: Raw `.text` opcode flip (`73` `jae` -> `72` `jb`) in `guarded_sub_dead`
            e11 = bytearray(eb_gs)
            e11[gs_text["offset"] + jcc_pc] = 0x72
            cases.append(("atk11_raw_text_opcode_flip", bytes(e11), bb_gs, cb_gs, 0))

            # Attack 12: Trailing extra Stage-8 instruction slot (`n_insns + 1`)
            b12 = bytearray(bb_add)
            struct.pack_into("<I", b12, meta_add["prog_off"] + 0, meta_add["n_insns"] + 1)
            cases.append(("atk12_trailing_extra_s8_slot", eb_add, bytes(b12), cb_add, 0))

            # Attack 13: `n_args != 8` (attempting to drop fresh `v1..v8` entry constraint)
            b13 = bytearray(bb_add)
            struct.pack_into("<I", b13, meta_add["prog_off"] + 4, 3)
            cases.append(("atk13_n_args_not_8_refused", eb_add, bytes(b13), cb_add, 0))

            # Attack 14: Forged `want_row` (`a + b + c + 8` instead of `+ 7`)
            b14 = bytearray(bb_add)
            want_off_a = struct.unpack_from("<I", b14, meta_add["prog_off"] + 16)[0]
            struct.pack_into("<Q", b14, meta_add["prog_off"] + want_off_a, 8)
            cases.append(("atk14_forged_want_row", eb_add, bytes(b14), cb_add, 0))

            # Attack 15: Forged dead-branch cert in `guarded_sub_dead`
            b15 = bytearray(bb_gs)
            po_gs = meta_gs["prog_off"]
            so_gs = meta_gs["states_off"]
            n_st_gs = struct.unpack_from("<I", b15, po_gs + 12)[0]
            jcc_si = next(
                i for i in range(n_st_gs)
                if struct.unpack_from("<I", b15, po_gs + 32 + struct.unpack_from("<I", b15, so_gs + i * 64)[0] * 16)[0] == 10
            )
            struct.pack_into("<I", b15, so_gs + jcc_si * 64 + 36, 0)
            cases.append(("atk15_forged_dead_branch_cert", eb_gs, bytes(b15), cb_gs, 0))

            # Attack 16: Corrupted Farkas certificate byte on `add3_plus7`
            b16 = bytearray(bb_add)
            po_a = meta_add["prog_off"]
            so_a = meta_add["states_off"]
            n_st_a = struct.unpack_from("<I", b16, po_a + 12)[0]
            add_si = next(
                i for i in range(n_st_a)
                if struct.unpack_from("<I", b16, po_a + 32 + struct.unpack_from("<I", b16, so_a + i * 64)[0] * 16)[0] in (3, 4)
            )
            struct.pack_into("<I", b16, so_a + add_si * 64 + 36, 0)
            cases.append(("atk16_corrupt_farkas_cert", eb_add, bytes(b16), cb_add, 0))

            # Attack 17: Stale RFLAGS smuggling across flag-clobbering `add` (`succ0.flag_valid = 1`!)
            b17 = bytearray(bb_add)
            add_succ = struct.unpack_from("<I", b17, so_a + add_si * 64 + 24)[0]
            struct.pack_into("<I", b17, so_a + add_succ * 64 + 20, 1)
            cases.append(("atk17_stale_flags_after_add", eb_add, bytes(b17), cb_add, 0))

            # Attack 18: `SHT_REL` (type 9) section targeting `.text` MUST be refused!
            e18 = bytearray(eb_s)
            s11_shoff = struct.unpack_from("<Q", eb_s, 40)[0]
            struct.pack_into("<I", e18, s11_shoff + rela_s["idx"] * 64 + 4, 9)
            cases.append(("atk18_sht_rel_targeting_text", bytes(e18), bb_s, cb_s, 0))

            # Attack 19: Malformed `.rela.text` entry with non-zero upper 32 bits of `r_offset`
            e19 = bytearray(eb_s)
            struct.pack_into("<I", e19, rela_s["offset"] + 4, 1)
            cases.append(("atk19_reloc_high_32_nonzero", bytes(e19), bb_s, cb_s, 0))

            # Attack 20: W^X violation on a DIFFERENT section (`.shstrtab` marked RWX!)
            e20 = bytearray(eb_add)
            struct.pack_into("<Q", e20, e_shoff + parsed_add["shstrndx"] * 64 + 8, 1 | 4)
            cases.append(("atk20_wx_violation_shstrtab", bytes(e20), bb_add, cb_add, 0))

            n_pos = sum(1 for c in cases if c[4] == 1)
            n_atk = sum(1 for c in cases if c[4] == 0)
            self.assertGreaterEqual(n_pos, 60)
            self.assertEqual(n_atk, 20)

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

            def stage11_c_body(fn_call):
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
                    f'    fprintf(stderr, "stage11_native: {n_pos}/{n_pos} raw x86-64 ELF64 + self-check '
                    f'(8 fns, 585 B, 160 insns) + {n_atk}/{n_atk} attacks OK in %.3f ms\\n", ms);'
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
{stage11_c_body(sym)}
    puts("verifier_stage11_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s11.c")
                exe_p = os.path.join(d, "run_s11")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage11_x86: OK")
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
                bin_p = os.path.join(d, "s11_arm64.bin")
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
typedef uint64_t (*s11_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
static s11_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = read_all(path, n);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s11_fn_t)((uint8_t *)p + entry_off);
}}
int main(void) {{
    s11_fn_t fn_s11 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage11_c_body("fn_s11")}
    puts("verifier_stage11_arm64: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s11_arm64.c")
                exe_p = os.path.join(d, "run_s11_arm64")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage11_arm64: OK")
                if r.stderr.strip():
                    print(r.stderr.strip(), file=sys.stderr)
            if IS_LINUX_X86 or IS_MAC_ARM:
                self.assertTrue(ran_native, "native host execution did not run")


if __name__ == "__main__":
    unittest.main()
