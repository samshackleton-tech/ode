#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 15 (`examples/verifier/verifier_stage15.ode`).

Verifies the end-to-end 3-input dual-ISA ELF64 auditor
`v_verify_mod_contract(elf, en, proof, pn, expect, xn) -> {0, 1}` in 100% pure
portable High-Level Ode composing Stage 14 (`s14`) and Stage 8 (`s8`) by BLAKE3
digest:
  1. Packs and dual-verifies (`odeverify` + `ode-verify2` = `shown`) on BOTH
     x86-64 and AArch64 with identical nameless contract ID
     `EXPECTED_STAGE15_CONTRACT` and 100% `.text` coverage (0 hooks, 0 undefs,
     `needs none`).
  2. Executes Stage 15 natively on real host silicon (Linux x86-64 ELF or Apple
     Silicon AArch64 `MAP_JIT`) across 24 cases (6 positive multi-function
     modules across both ISAs + 18 adversarial contract-binding, vacuous
     precondition, architecture-confusion, proof-container, and Stage-14 ELF
     attacks).
  3. Independent subject-module execution oracle: links and executes the
     verified multi-function subject ELF64 `.o` modules directly on real host
     silicon and compares their hardware return values against the mathematical
     specifications across boundary and interior inputs.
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
from test_verifier_stage9 import _enc_row95, _r_add, _r_const, _r_sub, _r_var
from test_verifier_stage11 import _r_rng
from test_verifier_stage13 import _r_ge, _r_le, _run_native_cases
from test_verifier_stage14 import _compile_multi_elf, _m, build_stage14_module_bundle

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

EXPECTED_STAGE15_CONTRACT = "zc6yrpk2go5fihclwpuk3i2bp5tzyrw7hr24agtpyqlu7kdlsmsq"


def _pack_stage15_arch(args):
    src_path, arch, obj, prf = args
    cache_dir = os.environ.get("ODE_STAGE15_PREBUILT_DIR")
    if cache_dir:
        tag = "x86_64" if arch == "x86_64" else "arm64"
        co = os.path.join(cache_dir, f"s15_{tag}.o")
        cp = os.path.join(cache_dir, f"s15_{tag}.proof")
        cd = os.path.join(cache_dir, f"s15_{tag}.src.b3")
        with open(src_path, "rb") as sf:
            src_b3 = ode_canon.blake3_b32(sf.read())
        if os.path.isfile(co) and os.path.isfile(cp) and os.path.isfile(cd):
            with open(cd, "r", encoding="utf-8") as df:
                cached_b3 = df.read().strip()
            if cached_b3 == src_b3:
                shutil.copy2(co, obj)
                shutil.copy2(cp, prf)
                res = ode_audit.audit_binary(
                    obj, proof_path=prf, expect_contract=EXPECTED_STAGE15_CONTRACT, verifier="both",
                )
                return arch, obj, res

    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_mod_contract",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS, "--store", os.path.join(ROOT, "std"),
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 15 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE15_CONTRACT, verifier="both",
    )
    return arch, obj, res


def pack_stage15_proof_container(bundle_bytes, certs_bytes):
    """Wrap `(bundle, certs)` in Stage 15's 16-byte `.proof` container header."""
    b_off = 16
    b_len = len(bundle_bytes)
    pad = (-b_len) & 7
    c_off = b_off + b_len + pad
    c_len = len(certs_bytes)
    hdr = struct.pack("<4I", b_off, b_len, c_off, c_len)
    return hdr + bundle_bytes + (b"\x00" * pad) + certs_bytes


def build_expected_contract(is_x86, sym_name, n_args, max_clob, want_row, pre_facts):
    """Encode Bob's independently supplied `ExpectedContract` binary manifest."""
    name_bytes = sym_name.encode("ascii")
    name_off = 32
    want_off = name_off + len(name_bytes)
    want_off = (want_off + 7) & ~7
    pre_off = want_off + 512
    buf = bytearray(pre_off)
    struct.pack_into(
        "<8I", buf, 0,
        is_x86, n_args, len(pre_facts), max_clob,
        name_off, len(name_bytes), want_off, pre_off,
    )
    buf[name_off:name_off + len(name_bytes)] = name_bytes
    buf[want_off:want_off + 512] = _enc_row95(want_row)
    for pf in pre_facts:
        buf.extend(_enc_row95(pf))
    return bytes(buf)


def _run_subject_module_native(elf_bytes, export_sym, n_args, vectors, tmpdir):
    """Independent subject-module execution oracle on real host silicon.

    Links/loads the compiled multi-function ELF64 `.o` module directly on the
    host CPU and verifies every `(args, want)` vector matches hardware output.
    """
    if IS_LINUX_X86:
        obj_p = os.path.join(tmpdir, f"subj_{export_sym}.o")
        drv_c = os.path.join(tmpdir, f"subj_{export_sym}.c")
        drv_bin = os.path.join(tmpdir, f"subj_{export_sym}")
        with open(obj_p, "wb") as f:
            f.write(elf_bytes)
        proto = (
            f"extern uint64_t {export_sym}(uint64_t);"
            if n_args == 1
            else f"extern uint64_t {export_sym}(uint64_t, uint64_t);"
        )
        checks = []
        for args, want in vectors:
            call = f"{export_sym}({args[0]}ULL)" if n_args == 1 else f"{export_sym}({args[0]}ULL, {args[1]}ULL)"
            checks.append(
                f'  if ((got = {call}) != {want}ULL) {{ printf("FAIL {export_sym}{args}: got=%llu want=%llu\\n", (unsigned long long)got, {want}ULL); return 1; }}'
            )
        src_c = (
            "#include <stdint.h>\n#include <stdio.h>\n"
            + proto + "\nint main(void) {\n  uint64_t got;\n"
            + "\n".join(checks)
            + f'\n  printf("SUBJECT_NATIVE_OK {export_sym} {len(vectors)}/{len(vectors)}\\n");\n  return 0;\n}}\n'
        )
        with open(drv_c, "w", encoding="utf-8") as f:
            f.write(src_c)
        rc = subprocess.run(["cc", "-O2", drv_c, obj_p, "-o", drv_bin], capture_output=True, text=True)
        if rc.returncode != 0:
            raise AssertionError(f"subject link failed:\n{rc.stdout}\n{rc.stderr}")
        rr = subprocess.run([drv_bin], capture_output=True, text=True)
        if rr.returncode != 0:
            raise AssertionError(f"subject exec failed:\n{rr.stdout}\n{rr.stderr}")
        return rr.stdout.strip()

    if IS_MAC_ARM:
        elf = ode_audit.parse_elf64(elf_bytes)
        text = bytearray(elf["by_name"][".text"][0]["body"])
        syms_by_idx = {s["index"]: s for s in elf["symbols"]}
        for rsec in elf["by_name"].get(".rela.text", []):
            rb = rsec["body"]
            for off in range(0, len(rb), 24):
                r_off, r_info, r_add = struct.unpack_from("<QQq", rb, off)
                r_sym = r_info >> 32
                r_type = r_info & 0xFFFFFFFF
                if r_type in (282, 283):
                    tgt_off = syms_by_idx[r_sym]["value"] + r_add
                    disp = (tgt_off - r_off) >> 2
                    w = struct.unpack_from("<I", text, r_off)[0]
                    struct.pack_into("<I", text, r_off, (w & 0xFC000000) | (disp & 0x03FFFFFF))
        entry_off = next(s["value"] for s in elf["symbols"] if s["name"] == export_sym)
        bin_p = os.path.join(tmpdir, f"subj_{export_sym}.bin")
        with open(bin_p, "wb") as f:
            f.write(text)
        drv_c = os.path.join(tmpdir, f"subj_{export_sym}.c")
        drv_bin = os.path.join(tmpdir, f"subj_{export_sym}")
        fn_ty = "uint64_t (*fn)(uint64_t)" if n_args == 1 else "uint64_t (*fn)(uint64_t, uint64_t)"
        checks = []
        for args, want in vectors:
            call = f"fn({args[0]}ULL)" if n_args == 1 else f"fn({args[0]}ULL, {args[1]}ULL)"
            checks.append(
                f'  if ((got = {call}) != {want}ULL) {{ printf("FAIL {export_sym}{args}: got=%llu want=%llu\\n", (unsigned long long)got, {want}ULL); return 1; }}'
            )
        src_c = f"""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
int main(void) {{
  FILE *fp = fopen("{bin_p}", "rb");
  fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
  uint8_t *tmp = (uint8_t *)malloc((size_t)sz);
  fread(tmp, 1, (size_t)sz, fp); fclose(fp);
  size_t msz = (size_t)((sz + 16383) & ~16383L);
  uint8_t *mem = (uint8_t *)mmap(NULL, msz, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
  pthread_jit_write_protect_np(0);
  memcpy(mem, tmp, (size_t)sz);
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(mem, (size_t)sz);
  {fn_ty} = ({fn_ty.replace("fn", "")})(mem + {entry_off});
  uint64_t got;
{chr(10).join(checks)}
  printf("SUBJECT_NATIVE_OK {export_sym} {len(vectors)}/{len(vectors)}\\n");
  free(tmp);
  return 0;
}}
"""
        with open(drv_c, "w", encoding="utf-8") as f:
            f.write(src_c)
        rc = subprocess.run(["cc", "-O2", drv_c, "-o", drv_bin], capture_output=True, text=True)
        if rc.returncode != 0:
            raise AssertionError(f"subject arm64 jit compile failed:\n{rc.stdout}\n{rc.stderr}")
        rr = subprocess.run([drv_bin], capture_output=True, text=True)
        if rr.returncode != 0:
            raise AssertionError(f"subject arm64 jit exec failed:\n{rr.stdout}\n{rr.stderr}")
        return rr.stdout.strip()

    return "SKIP"


class TestVerifierStage15(unittest.TestCase):
    def test_stage15_end_to_end_contract_binding_and_subject_oracle(self):
        src_path = os.path.join(VER, "verifier_stage15.ode")
        with tempfile.TemporaryDirectory(prefix="ode_stage15_") as d:
            jobs = [
                (src_path, "x86_64", os.path.join(d, "s15_x86_64.o"), os.path.join(d, "s15_x86_64.proof")),
                (src_path, "arm64", os.path.join(d, "s15_arm64.o"), os.path.join(d, "s15_arm64.proof")),
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                results = list(pool.map(_pack_stage15_arch, jobs))

            objs, syms, covs = {}, {}, {}
            for arch, obj, res in results:
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE15_CONTRACT)
                self.assertEqual(res["coverage"]["hooks"], 0)
                self.assertEqual(res["coverage"]["undef_symbols"], 0)
                self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
                objs[arch] = obj
                syms[arch] = res["symbol"]
                covs[arch] = res["coverage"]
            self.assertEqual(syms["x86_64"], syms["arm64"])
            print(
                f"stage15_pack: x86_64={covs['x86_64']['functions']} fns / "
                f"{covs['x86_64']['instructions']} insns ({covs['x86_64']['code_bytes']} B), "
                f"arm64={covs['arm64']['functions']} fns / "
                f"{covs['arm64']['instructions']} insns ({covs['arm64']['code_bytes']} B), "
                f"contract={EXPECTED_STAGE15_CONTRACT}",
                file=sys.stderr,
            )

            cases = []  # (label, elf_bytes, proof_bytes, expect_bytes, want_ret)

            # ---- 1. Real 2-function module: helper_add2 -> caller_add5 (BOTH ISAs) ----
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
            eb_a5, names_a5 = _compile_multi_elf(src_add5, ["helper_add2", "caller_add5"], "caller_add5", "arm64", d)
            a5_pre = _r_rng(1, 0, 500)
            a5_want = _r_add(_r_var(1), _r_const(5))
            a5_cm = _m(0, 8, 9)
            mod_a5 = build_stage14_module_bundle(eb_a5, [
                {"sym_name": names_a5[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(1, 0, 1000), "want_row": _r_add(_r_var(1), _r_const(2))},
                {"sym_name": names_a5[1], "n_args": 1, "clobber_mask": a5_cm,
                 "pre_facts": a5_pre, "want_row": a5_want},
            ], is_x86=0)
            prf_a5 = pack_stage15_proof_container(mod_a5[1], mod_a5[2])
            exp_a5 = build_expected_contract(0, names_a5[1], 1, a5_cm, a5_want, a5_pre)
            cases.append(("pos_arm64_2fn_caller_add5", eb_a5, prf_a5, exp_a5, 1))

            eb_x5, names_x5 = _compile_multi_elf(src_add5, ["helper_add2", "caller_add5"], "caller_add5", "x86_64", d)
            x5_pre = _r_rng(2, 0, 500)
            x5_want = _r_add(_r_var(2), _r_const(5))
            x5_cm = _m(0, 1, 5, 6, 8)
            mod_x5 = build_stage14_module_bundle(eb_x5, [
                {"sym_name": names_x5[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(2, 0, 1000), "want_row": _r_add(_r_var(2), _r_const(2))},
                {"sym_name": names_x5[1], "n_args": 1, "clobber_mask": x5_cm,
                 "pre_facts": x5_pre, "want_row": x5_want},
            ], is_x86=1)
            prf_x5 = pack_stage15_proof_container(mod_x5[1], mod_x5[2])
            exp_x5 = build_expected_contract(1, names_x5[1], 1, x5_cm, x5_want, x5_pre)
            cases.append(("pos_x86_2fn_caller_add5", eb_x5, prf_x5, exp_x5, 1))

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
            eb_al2, names_al2 = _compile_multi_elf(src_loop2, ["add2", "loop_add2"], "loop_add2", "arm64", d)
            p_al2 = ode_audit.parse_elf64(eb_al2)
            tsec_al2 = p_al2["by_name"][".text"][0]
            top_sym_al2 = next(s for s in p_al2["symbols"] if s["name"] == names_al2[1])
            al2_words = [
                struct.unpack_from("<I", eb_al2, tsec_al2["offset"] + top_sym_al2["value"] + j * 4)[0]
                for j in range(top_sym_al2["size"] // 4)
            ]
            al2_r_acc = al2_words[2] & 31
            al2_r_i = al2_words[3] & 31
            al2_loop_regs = [_r_var(k + 1) for k in range(16)]
            al2_loop_regs[al2_r_acc] = _r_var(9)
            al2_loop_regs[al2_r_i] = _r_var(10)
            al2_places = {
                8: {
                    "n_vars": 10, "rv": _m(1, al2_r_acc, al2_r_i), "fm": (16 << 16) | 2,
                    "regs": al2_loop_regs,
                    "facts": (
                        _r_rng(1, 0, 100) + _r_rng(2, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_var(10)))),
                           _r_le(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_var(10))))]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib, ra=al2_r_acc, ri=al2_r_i: {
                        **{k: _r_var(k) for k in range(1, 9)}, 9: cr[ra], 10: cr[ri],
                    },
                }
            }
            al2_pre = _r_rng(1, 0, 100) + _r_rng(2, 0, 100)
            al2_want = _r_add(_r_var(1), _r_add(_r_var(2), _r_var(2)))
            al2_cm = _m(0, 8, al2_r_acc, al2_r_i)
            mod_al2 = build_stage14_module_bundle(eb_al2, [
                {"sym_name": names_al2[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(1, 0, 2000), "want_row": _r_add(_r_var(1), _r_const(2))},
                {"sym_name": names_al2[1], "n_args": 2, "clobber_mask": al2_cm,
                 "pre_facts": al2_pre, "want_row": al2_want, "places": al2_places},
            ], is_x86=0)
            prf_al2 = pack_stage15_proof_container(mod_al2[1], mod_al2[2])
            exp_al2 = build_expected_contract(0, names_al2[1], 2, al2_cm, al2_want, al2_pre)
            cases.append(("pos_arm64_2fn_loop_add2", eb_al2, prf_al2, exp_al2, 1))

            eb_xl2, names_xl2 = _compile_multi_elf(src_loop2, ["add2", "loop_add2"], "loop_add2", "x86_64", d)
            xl2_regs = [_r_var(k + 1) for k in range(16)]
            xl2_regs[5] = _r_var(9); xl2_regs[6] = _r_var(10)
            xl2_places = {
                3: {
                    "n_vars": 10, "rv": _m(2, 5, 6), "fm": 8 << 16, "regs": xl2_regs,
                    "facts": (
                        _r_rng(2, 0, 100) + _r_rng(3, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(3))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(2), _r_add(_r_var(10), _r_var(10)))),
                           _r_le(_r_var(9), _r_add(_r_var(2), _r_add(_r_var(10), _r_var(10))))]
                    ),
                    "measure": _r_sub(_r_var(3), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[5], 10: cr[6]},
                }
            }
            xl2_pre = _r_rng(2, 0, 100) + _r_rng(3, 0, 100)
            xl2_want = _r_add(_r_var(2), _r_add(_r_var(3), _r_var(3)))
            xl2_cm = _m(0, 1, 5, 6, 8)
            mod_xl2 = build_stage14_module_bundle(eb_xl2, [
                {"sym_name": names_xl2[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(2, 0, 2000), "want_row": _r_add(_r_var(2), _r_const(2))},
                {"sym_name": names_xl2[1], "n_args": 2, "clobber_mask": xl2_cm,
                 "pre_facts": xl2_pre, "want_row": xl2_want, "places": xl2_places},
            ], is_x86=1)
            prf_xl2 = pack_stage15_proof_container(mod_xl2[1], mod_xl2[2])
            exp_xl2 = build_expected_contract(1, names_xl2[1], 2, xl2_cm, xl2_want, xl2_pre)
            cases.append(("pos_x86_2fn_loop_add2", eb_xl2, prf_xl2, exp_xl2, 1))

            # ---- 3. Real 3-function modules (arm64 nested chain + x86-64 two callees) ----
            src_chain3 = """\
fn add2(x: number) -> u64
    requires x <= 2000
    returns x + 2
    trace depends on x
{ var r: u64 := x; r := r + 2; return r }
fn add3(x: number) -> u64
    requires x <= 1500
    returns x + 3
    trace depends on x
{ let t: u64 := add2(x); return t + 1 }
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
    { acc := add3(acc); i := i + 1 }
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
            c3_r_acc = c3_words[2] & 31; c3_r_i = c3_words[3] & 31
            c3_regs = [_r_var(k + 1) for k in range(16)]
            c3_regs[c3_r_acc] = _r_var(9); c3_regs[c3_r_i] = _r_var(10)
            c3_places = {
                8: {
                    "n_vars": 10, "rv": _m(1, c3_r_acc, c3_r_i), "fm": (16 << 16) | 2, "regs": c3_regs,
                    "facts": (
                        _r_rng(1, 0, 100) + _r_rng(2, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_add(_r_var(10), _r_var(10))))),
                           _r_le(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_add(_r_var(10), _r_var(10)))))]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib, ra=c3_r_acc, ri=c3_r_i: {
                        **{k: _r_var(k) for k in range(1, 9)}, 9: cr[ra], 10: cr[ri],
                    },
                }
            }
            c3_pre = _r_rng(1, 0, 100) + _r_rng(2, 0, 100)
            c3_want = _r_add(_r_var(1), _r_add(_r_var(2), _r_add(_r_var(2), _r_var(2))))
            c3_cm = _m(0, 8, c3_r_acc, c3_r_i)
            mod_c3 = build_stage14_module_bundle(eb_c3, [
                {"sym_name": names_c3[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(1, 0, 2000), "want_row": _r_add(_r_var(1), _r_const(2))},
                {"sym_name": names_c3[1], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(1, 0, 1500), "want_row": _r_add(_r_var(1), _r_const(3))},
                {"sym_name": names_c3[2], "n_args": 2, "clobber_mask": c3_cm,
                 "pre_facts": c3_pre, "want_row": c3_want, "places": c3_places},
            ], is_x86=0)
            prf_c3 = pack_stage15_proof_container(mod_c3[1], mod_c3[2])
            exp_c3 = build_expected_contract(0, names_c3[2], 2, 0xFFFF, c3_want, c3_pre)
            cases.append(("pos_arm64_3fn_nested_chain_loop", eb_c3, prf_c3, exp_c3, 1))

            src_two_c = """\
fn inc2(x: number) -> u64
    requires x <= 2000
    returns x + 2
    trace depends on x
{ var r: u64 := x; r := r + 2; return r }
fn inc3(x: number) -> u64
    requires x <= 2000
    returns x + 3
    trace depends on x
{ var r: u64 := x; r := r + 3; return r }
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
    { acc := inc2(acc); acc := inc3(acc); i := i + 1 }
    return acc
}
"""
            eb_x2c, names_x2c = _compile_multi_elf(src_two_c, ["inc2", "inc3", "loop_two"], "loop_two", "x86_64", d)
            x2c_regs = [_r_var(k + 1) for k in range(16)]
            x2c_regs[5] = _r_var(9); x2c_regs[6] = _r_var(10)
            five_i = _r_add(_r_var(10), _r_add(_r_var(10), _r_add(_r_var(10), _r_add(_r_var(10), _r_var(10)))))
            five_n = _r_add(_r_var(3), _r_add(_r_var(3), _r_add(_r_var(3), _r_add(_r_var(3), _r_var(3)))))
            x2c_places = {
                3: {
                    "n_vars": 10, "rv": _m(2, 5, 6), "fm": 8 << 16, "regs": x2c_regs,
                    "facts": (
                        _r_rng(2, 0, 100) + _r_rng(3, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(3))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(2), five_i)), _r_le(_r_var(9), _r_add(_r_var(2), five_i))]
                    ),
                    "measure": _r_sub(_r_var(3), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {**{k: _r_var(k) for k in range(1, 9)}, 9: cr[5], 10: cr[6]},
                }
            }
            x2c_pre = _r_rng(2, 0, 100) + _r_rng(3, 0, 100)
            x2c_cm = _m(0, 1, 5, 6, 8)
            five_n_row = _r_add(_r_var(2), five_n)
            mod_x2c = build_stage14_module_bundle(eb_x2c, [
                {"sym_name": names_x2c[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(2, 0, 2000), "want_row": _r_add(_r_var(2), _r_const(2))},
                {"sym_name": names_x2c[1], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(2, 0, 2000), "want_row": _r_add(_r_var(2), _r_const(3))},
                {"sym_name": names_x2c[2], "n_args": 2, "clobber_mask": x2c_cm,
                 "pre_facts": x2c_pre, "want_row": five_n_row, "places": x2c_places},
            ], is_x86=1)
            prf_x2c = pack_stage15_proof_container(mod_x2c[1], mod_x2c[2])
            exp_x2c = build_expected_contract(1, names_x2c[2], 2, 0x1FF, five_n_row, x2c_pre)
            cases.append(("pos_x86_3fn_two_callees_loop", eb_x2c, prf_x2c, exp_x2c, 1))

            # =====================================================================
            # 18 ADVERSARIAL EXPECTED-CONTRACT & END-TO-END ATTACKS (ALL MUST -> 0)
            # =====================================================================

            # 01 & 02: Target architecture confusion (`is_x86` mismatch against ELF `e_machine`)
            e01 = bytearray(exp_a5); struct.pack_into("<I", e01, 0, 1)
            cases.append(("atk01_wrong_arch_x86_expect_on_arm64_elf", eb_a5, prf_a5, bytes(e01), 0))
            e02 = bytearray(exp_x5); struct.pack_into("<I", e02, 0, 0)
            cases.append(("atk02_wrong_arch_arm64_expect_on_x86_elf", eb_x5, prf_x5, bytes(e02), 0))

            # 03 & 04: Export symbol name mismatch (exact same length with 1 char flipped / truncated length)
            bad_name = names_a5[1][:-1] + ("X" if names_a5[1][-1] != "X" else "Y")
            self.assertEqual(len(bad_name), len(names_a5[1]))
            exp03 = build_expected_contract(0, bad_name, 1, a5_cm, a5_want, a5_pre)
            cases.append(("atk03_wrong_export_name_byte", eb_a5, prf_a5, exp03, 0))
            exp04 = build_expected_contract(1, names_x5[1][:-1], 1, x5_cm, x5_want, x5_pre)
            cases.append(("atk04_wrong_export_name_length", eb_x5, prf_x5, exp04, 0))

            # 05: Arity mismatch (`exp_n_args != fn n_args`)
            exp05 = build_expected_contract(0, names_a5[1], 2, a5_cm, a5_want, a5_pre)
            cases.append(("atk05_wrong_export_n_args", eb_a5, prf_a5, exp05, 0))

            # 06: Export clobbers a register NOT permitted by Bob's `exp_max_clob` (remove bit 9 on arm64!)
            exp06 = build_expected_contract(0, names_a5[1], 1, a5_cm & ~(1 << 9), a5_want, a5_pre)
            cases.append(("atk06_export_clobber_exceeds_max_clob", eb_a5, prf_a5, exp06, 0))

            # 07: x86-64 `ExpectedContract` header illegally permitting callee-saved RBX (bit 9)
            exp07 = build_expected_contract(1, names_x5[1], 1, x5_cm | (1 << 9), x5_want, x5_pre)
            cases.append(("atk07_x86_expect_permits_callee_saved_rbx", eb_x5, prf_x5, exp07, 0))

            # 08 & 09: Return specification mismatch (`a + 6` vs `a + 5`; `a + 3*n` vs `a + 2*n`)
            exp08 = build_expected_contract(0, names_a5[1], 1, a5_cm, _r_add(_r_var(1), _r_const(6)), a5_pre)
            cases.append(("atk08_forged_return_row_const", eb_a5, prf_a5, exp08, 0))
            exp09 = build_expected_contract(
                1, names_xl2[1], 2, xl2_cm, _r_add(_r_var(2), _r_add(_r_var(3), _r_add(_r_var(3), _r_var(3)))), xl2_pre,
            )
            cases.append(("atk09_forged_return_row_var_coeff", eb_xl2, prf_xl2, exp09, 0))

            # 10 & 11: Weakened / vacuous bundle preconditions vs Bob's expected preconditions
            # (with paired positive controls proving Stage 14 accepts each bundle against its own manifest!).
            # Build a genuinely valid Stage-14 proof of `caller_add5` ONLY under `0 <= a <= 10` (not `<= 500`)!
            a5_narrow_pre = _r_rng(1, 0, 10)
            mod_a5_narrow = build_stage14_module_bundle(eb_a5, [
                {"sym_name": names_a5[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(1, 0, 1000), "want_row": _r_add(_r_var(1), _r_const(2))},
                {"sym_name": names_a5[1], "n_args": 1, "clobber_mask": a5_cm,
                 "pre_facts": a5_narrow_pre, "want_row": a5_want},
            ], is_x86=0)
            prf_a5_narrow = pack_stage15_proof_container(mod_a5_narrow[1], mod_a5_narrow[2])
            exp_a5_narrow = build_expected_contract(0, names_a5[1], 1, a5_cm, a5_want, a5_narrow_pre)
            # Positive control: Stage 15 accepts the narrowed proof against its matching narrow manifest.
            cases.append(("pos_ctrl_narrow_precondition", eb_a5, prf_a5_narrow, exp_a5_narrow, 1))
            # Against Bob's `exp_a5` (`0 <= a <= 500`), Stage 15 MUST reject the narrowed proof!
            cases.append(("atk10_weakened_precondition_bound", eb_a5, prf_a5_narrow, exp_a5, 0))

            # Contradictory precondition (`a <= -1` added, keeping `want_row` FIXED to `x5_want` so ONLY
            # precondition binding is isolated!) rejected against Bob's `exp_x5`!
            x5_vac_pre = x5_pre + [_r_le(_r_var(2), _r_const(-1))]
            mod_x5_vac = build_stage14_module_bundle(eb_x5, [
                {"sym_name": names_x5[0], "n_args": 1, "clobber_mask": _m(0, 8),
                 "pre_facts": _r_rng(2, 0, 1000), "want_row": _r_add(_r_var(2), _r_const(2))},
                {"sym_name": names_x5[1], "n_args": 1, "clobber_mask": x5_cm,
                 "pre_facts": x5_vac_pre, "want_row": x5_want},
            ], is_x86=1)
            prf_x5_vac = pack_stage15_proof_container(mod_x5_vac[1], mod_x5_vac[2])
            exp_x5_vac = build_expected_contract(1, names_x5[1], 1, x5_cm, x5_want, x5_vac_pre)
            # Positive control: Stage 14 + Stage 15 accept the vacuous bundle against its own contradictory manifest.
            cases.append(("pos_ctrl_vacuous_precondition", eb_x5, prf_x5_vac, exp_x5_vac, 1))
            # Against Bob's non-vacuous `exp_x5`, Stage 15 MUST reject!
            cases.append(("atk11_contradictory_vacuous_precondition", eb_x5, prf_x5_vac, exp_x5, 0))

            # 12 & 13: Precondition count mismatch (extra / missing row in expected contract)
            exp12 = build_expected_contract(0, names_a5[1], 1, a5_cm, a5_want, a5_pre + [_r_le(_r_var(1), _r_const(500))])
            cases.append(("atk12_extra_precondition_count", eb_a5, prf_a5, exp12, 0))
            exp13 = build_expected_contract(1, names_x5[1], 1, x5_cm, x5_want, x5_pre[:1])
            cases.append(("atk13_missing_precondition_count", eb_x5, prf_x5, exp13, 0))

            # 14 & 15: Malformed `.proof` wrapper container (truncated / overlapping header)
            cases.append(("atk14_truncated_proof_container", eb_a5, prf_a5[:-4], exp_a5, 0))
            p15 = bytearray(prf_a5); struct.pack_into("<I", p15, 0, 8)
            cases.append(("atk15_overlapping_header_bundle_off", eb_a5, bytes(p15), exp_a5, 0))

            # 16, 17, 18: Underlying Stage-14 ELF/reloc attacks propagated through `v_verify_mod_contract`
            eb_ctors = bytearray(eb_x5)
            shoff_x = struct.unpack_from("<Q", eb_ctors, 40)[0]
            shnum_x = struct.unpack_from("<H", eb_ctors, 60)[0]
            sh_tbl = bytes(eb_ctors[shoff_x:shoff_x + shnum_x * 64])
            while len(eb_ctors) % 8 != 0: eb_ctors.append(0)
            pay_off = len(eb_ctors); eb_ctors.extend(b"\x00" * 8)
            new_shoff = len(eb_ctors); eb_ctors.extend(sh_tbl)
            eb_ctors.extend(struct.pack("<IIQQQQIIQQ", 0, 1, 3, 0, pay_off, 8, 0, 0, 8, 0))
            struct.pack_into("<Q", eb_ctors, 40, new_shoff)
            struct.pack_into("<H", eb_ctors, 60, shnum_x + 1)
            cases.append(("atk16_underlying_s14_alloc_ctors_section", bytes(eb_ctors), prf_x5, exp_x5, 0))

            mx5 = mod_x5[3]
            gap_x = mx5["fns"][0]["fn_off"] + mx5["fns"][0]["fn_sz"]
            self.assertLess(gap_x, mx5["fns"][1]["fn_off"])
            eb_gap = bytearray(eb_x5)
            eb_gap[mx5["text_sec"]["offset"] + gap_x] = 0xCC
            cases.append(("atk17_underlying_s14_non_nop_text_gap", bytes(eb_gap), prf_x5, exp_x5, 0))

            m2c = mod_x2c[3]
            eb_rel = bytearray(eb_x2c)
            rsec_2c = m2c["rela_sec"]
            _, ri0, _ = struct.unpack_from("<QQq", eb_rel, rsec_2c["offset"])
            struct.pack_into("<Q", eb_rel, rsec_2c["offset"] + 8, (m2c["fns"][1]["sym_idx"] << 32) | (ri0 & 0xFFFFFFFF))
            cases.append(("atk18_underlying_s14_forged_rela_target", bytes(eb_rel), prf_x2c, exp_x2c, 0))

            # Execute ALL 24 cases natively on real host silicon!
            if IS_LINUX_X86:
                out_str = _run_native_cases(objs["x86_64"], syms["x86_64"], cases, d)
            elif IS_MAC_ARM:
                out_str = _run_native_cases(objs["arm64"], syms["arm64"], cases, d)
            else:
                self.skipTest("host platform not Linux x86-64 or macOS arm64")

            print(out_str, file=sys.stderr)
            self.assertIn(f"STAGE13_NATIVE {len(cases)}/{len(cases)} fails=0", out_str)

            # ---- Independent Real-Silicon Subject Execution Oracle (Audit 29B H4!) ----
            if IS_LINUX_X86:
                o1 = _run_subject_module_native(eb_x5, names_x5[1], 1, [((a,), a + 5) for a in (0, 1, 42, 250, 500)], d)
                o2 = _run_subject_module_native(eb_xl2, names_xl2[1], 2, [((a, n), a + 2 * n) for a, n in ((0, 0), (7, 1), (10, 15), (100, 100))], d)
                o3 = _run_subject_module_native(eb_x2c, names_x2c[2], 2, [((a, n), a + 5 * n) for a, n in ((0, 0), (3, 1), (17, 20), (100, 100))], d)
                for o in (o1, o2, o3):
                    print(o, file=sys.stderr)
                    self.assertIn("SUBJECT_NATIVE_OK", o)
            elif IS_MAC_ARM:
                o1 = _run_subject_module_native(eb_a5, names_a5[1], 1, [((a,), a + 5) for a in (0, 1, 42, 250, 500)], d)
                o2 = _run_subject_module_native(eb_al2, names_al2[1], 2, [((a, n), a + 2 * n) for a, n in ((0, 0), (7, 1), (10, 15), (100, 100))], d)
                o3 = _run_subject_module_native(eb_c3, names_c3[2], 2, [((a, n), a + 3 * n) for a, n in ((0, 0), (3, 1), (17, 20), (100, 100))], d)
                for o in (o1, o2, o3):
                    print(o, file=sys.stderr)
                    self.assertIn("SUBJECT_NATIVE_OK", o)


if __name__ == "__main__":
    unittest.main()
