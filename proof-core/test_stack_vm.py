#!/usr/bin/env python3
"""Causal and native-execution test suite for the Bitcoin-Script / Forth
Bounded Stack VM (`proof-core/examples/forth/stack_vm.ode`).

Dual-verifies all 3 exported kernels (`script_validate`, `script_eval`,
`script_check_spend`) under both Lean 4 `odeverify` and standalone Rust
`ode-verify2` across x86-64 and AArch64 with identical nameless contract IDs,
and executes the compiled machine code natively on x86-64 Linux and Apple
Silicon AArch64.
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
SRC = os.path.join(HERE, "examples", "forth", "stack_vm.ode")

for p in (HERE, LANG):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
IS_MAC_ARM = platform.system() == "Darwin" and platform.machine() in ("arm64", "aarch64")

EXPECTED_CONTRACTS = {
    "script_validate":    "xfbprzkpaaxewaes33cggx4bqxomw4ejz6z6opg3qlorvsugewhq",
    "script_eval":        "faajcscqmtvo7lcrh5varao2lmjb3mmqswuzz44dcql7zg6hamkq",
    "script_check_spend": "426zkjkuvmvwgap4kugucwuss7dxmba3iy76xo3ptiobow3w6xka",
}

TRAP = 1 << 32

# Real Bitcoin Script opcode byte encodings
OP_0 = 0x00
OP_PUSH1 = 0x01
OP_PUSH2 = 0x02
OP_1, OP_2, OP_3, OP_4, OP_5, OP_7, OP_10, OP_16 = 0x51, 0x52, 0x53, 0x54, 0x55, 0x57, 0x5A, 0x60
OP_IF, OP_ELSE, OP_ENDIF, OP_VERIFY, OP_RETURN = 0x63, 0x67, 0x68, 0x69, 0x6A
OP_DROP, OP_DUP, OP_NIP, OP_OVER, OP_ROT, OP_SWAP = 0x75, 0x76, 0x77, 0x78, 0x7B, 0x7C
OP_EQUAL, OP_EQUALVERIFY = 0x87, 0x88
OP_1ADD, OP_1SUB, OP_NOT = 0x8B, 0x8C, 0x91
OP_ADD, OP_SUB, OP_BOOLAND, OP_BOOLOR, OP_LESSTHAN, OP_GREATERTHAN = 0x93, 0x94, 0x9A, 0x9B, 0x9F, 0xA0


def _pack_kernel(args):
    fn, arch, obj, prf = args
    tool = os.path.join(LANG, "ode_tool.py")
    r = subprocess.run(
        [
            sys.executable, tool, "pack", SRC,
            "--fn", fn, "--target", arch, "--c-abi",
            "--verifier", "both",
            "--out", obj, "--proof", prf,
        ],
        capture_output=True, text=True,
    )
    if r.returncode != 0:
        raise AssertionError(f"pack failed for {fn}/{arch}:\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_CONTRACTS[fn], verifier="both",
    )
    return fn, arch, obj, res


def _c_bytes(b: bytes) -> str:
    return ", ".join(str(x) for x in b) if b else "0"


class StackVmTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
    def test_stack_vm_dual_verify_and_native_execution(self):
        self.assertTrue(os.path.isfile(SRC))
        fns = list(EXPECTED_CONTRACTS.keys())
        with tempfile.TemporaryDirectory(prefix="ode_stackvm_") as d:
            tasks = [
                (fn, arch, os.path.join(d, f"{fn}_{arch}.o"), os.path.join(d, f"{fn}_{arch}.proof"))
                for fn in fns for arch in ("x86_64", "arm64")
            ]
            objs, syms, cids = {}, {}, {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
                for fn, arch, obj, res in pool.map(_pack_kernel, tasks):
                    self.assertEqual(res["verdict"], "shown", f"{fn}/{arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_CONTRACTS[fn])
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res["verifiers"]["verify2"]["ok"])
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    objs[(fn, arch)] = obj
                    syms[(fn, arch)] = res["symbol"]
                    cids[(fn, arch)] = res["contract_b32"]
            for fn in fns:
                self.assertEqual(cids[(fn, "x86_64")], cids[(fn, "arm64")], f"cross-arch ID mismatch on {fn}")

            if not ((IS_LINUX_X86 or IS_MAC_ARM) and shutil.which("cc")):
                return

            host_arch = "x86_64" if IS_LINUX_X86 else "arm64"

            # (label, bytecode, fuel, want_valid, want_eval, want_spend)
            cases = [
                # Basic arithmetic & constants
                ("add_2_3", bytes([OP_2, OP_3, OP_ADD]), 10, 1, 5, 1),
                ("push1_push2_add", bytes([OP_PUSH1, 200, OP_PUSH2, 0x34, 0x12, OP_ADD]), 10, 1, 200 + 0x1234, 1),
                ("sub_wrap_u32", bytes([OP_0, OP_1, OP_SUB]), 10, 1, 0xFFFFFFFF, 1),
                ("1add_1sub_not", bytes([OP_1, OP_1ADD, OP_1SUB, OP_1SUB, OP_NOT]), 10, 1, 1, 1),
                ("eval_zero_not_spendable", bytes([OP_3, OP_3, OP_SUB]), 10, 1, 0, 0),
                # Stack manipulation: DUP, SWAP, OVER, ROT, NIP, DROP
                ("dup_add_eqverify", bytes([OP_5, OP_DUP, OP_ADD, OP_10, OP_EQUALVERIFY, OP_1]), 20, 1, 1, 1),
                ("swap_sub", bytes([OP_3, OP_10, OP_SWAP, OP_SUB]), 10, 1, 7, 1),
                ("over_add_nip", bytes([OP_2, OP_5, OP_OVER, OP_ADD, OP_NIP]), 20, 1, 7, 1),
                ("rot_3items", bytes([OP_1, OP_2, OP_3, OP_ROT]), 10, 1, 1, 1),
                ("drop_leaves_second", bytes([OP_7, OP_16, OP_DROP]), 10, 1, 7, 1),
                # Comparisons & boolean ops
                ("lt_gt_booland", bytes([OP_2, OP_5, OP_LESSTHAN, OP_7, OP_3, OP_GREATERTHAN, OP_BOOLAND]), 20, 1, 1, 1),
                ("boolor_false_true", bytes([OP_0, OP_0, OP_BOOLOR, OP_5, OP_BOOLOR]), 20, 1, 1, 1),
                # Nested IF / ELSE / ENDIF skipping an inactive OP_RETURN & OP_PUSH2!
                ("if_true_skips_else_return", bytes([
                    OP_1, OP_IF, OP_7, OP_ELSE, OP_RETURN, OP_PUSH2, 0xFF, 0xFF, OP_ENDIF
                ]), 30, 1, 7, 1),
                ("if_false_enters_else", bytes([
                    OP_0, OP_IF, OP_RETURN, OP_ELSE, OP_5, OP_2, OP_ADD, OP_ENDIF
                ]), 30, 1, 7, 1),
                ("nested_if_skip_inside_skip", bytes([
                    OP_0, OP_IF,
                        OP_1, OP_IF, OP_RETURN, OP_ELSE, OP_RETURN, OP_ENDIF,
                    OP_ELSE,
                        OP_1, OP_IF, OP_PUSH1, 42, OP_ELSE, OP_RETURN, OP_ENDIF,
                    OP_ENDIF,
                ]), 50, 1, 42, 1),
                # P2PKH-style puzzle: DUP + EQUALVERIFY + VERIFY
                ("hash_puzzle_pass", bytes([OP_PUSH1, 99, OP_DUP, OP_PUSH1, 99, OP_EQUALVERIFY, OP_PUSH1, 99, OP_EQUAL]), 20, 1, 1, 1),
                ("hash_puzzle_fail_eqverify", bytes([OP_PUSH1, 99, OP_DUP, OP_PUSH1, 98, OP_EQUALVERIFY, OP_1]), 20, 1, TRAP, 0),
                # Runtime traps
                ("op_return_traps", bytes([OP_1, OP_RETURN]), 10, 1, TRAP, 0),
                ("op_verify_zero_traps", bytes([OP_0, OP_VERIFY, OP_1]), 10, 1, TRAP, 0),
                ("stack_underflow_traps", bytes([OP_1, OP_ADD]), 10, 1, TRAP, 0),
                ("stack_overflow_5th_push", bytes([OP_1, OP_2, OP_3, OP_4, OP_5]), 10, 1, TRAP, 0),
                ("empty_stack_at_end_traps", bytes([OP_1, OP_DROP]), 10, 1, TRAP, 0),
                ("out_of_fuel_traps", bytes([OP_1, OP_1ADD, OP_1ADD, OP_1ADD]), 2, 1, TRAP, 0),
                # Static validator rejections (and runtime traps too)
                ("bad_unclosed_if", bytes([OP_1, OP_IF, OP_1]), 10, 0, TRAP, 0),
                ("bad_stray_else", bytes([OP_1, OP_ELSE, OP_ENDIF]), 10, 0, TRAP, 0),
                ("bad_stray_endif", bytes([OP_1, OP_ENDIF]), 10, 0, TRAP, 0),
                ("bad_unknown_opcode", bytes([OP_1, 0xFE]), 10, 0, TRAP, 0),
                ("bad_truncated_push1", bytes([OP_PUSH1]), 10, 0, TRAP, 0),
                ("bad_truncated_push2", bytes([OP_PUSH2, 0x01]), 10, 0, TRAP, 0),
            ]

            if IS_LINUX_X86:
                f_val = syms[("script_validate", host_arch)]
                f_ev = syms[("script_eval", host_arch)]
                f_sp = syms[("script_check_spend", host_arch)]
                fn_decls = [
                    f"extern uint64_t {f_val}(const uint8_t*, uint64_t);",
                    f"extern uint64_t {f_ev}(const uint8_t*, uint64_t, uint64_t);",
                    f"extern uint64_t {f_sp}(const uint8_t*, uint64_t, uint64_t);",
                ]
                setup_jit = ""
            else:
                f_val, f_ev, f_sp = "f_val", "f_ev", "f_sp"
                fn_decls = [
                    "#include <sys/mman.h>",
                    "#include <libkern/OSCacheControl.h>",
                    "#include <pthread.h>",
                    "typedef uint64_t (*val_t)(const uint8_t*, uint64_t);",
                    "typedef uint64_t (*run_t)(const uint8_t*, uint64_t, uint64_t);",
                    "static void *map_bin(const char *path, size_t n, size_t entry_off) {",
                    "  size_t psz = (n + 16383) & ~(size_t)16383;",
                    "  void *mem = mmap(NULL, psz, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANONYMOUS|MAP_JIT, -1, 0);",
                    "  if (mem == MAP_FAILED) exit(2);",
                    "  pthread_jit_write_protect_np(0);",
                    '  FILE *f = fopen(path, "rb"); fread(mem, 1, n, f); fclose(f);',
                    "  pthread_jit_write_protect_np(1);",
                    "  sys_icache_invalidate(mem, n);",
                    "  return (uint8_t*)mem + entry_off;",
                    "}",
                ]
                jit_lines = []
                for var, fn, ty in [
                    ("f_val", "script_validate", "val_t"),
                    ("f_ev", "script_eval", "run_t"),
                    ("f_sp", "script_check_spend", "run_t"),
                ]:
                    with open(objs[(fn, "arm64")], "rb") as ff:
                        parsed = ode_audit.parse_elf64(ff.read())
                    tsec = parsed["by_name"][".text"][0]
                    tbuf = bytearray(tsec["body"])
                    sym_by_idx = {s["index"]: s for s in parsed["symbols"]}
                    entry_off = next(s["value"] for s in parsed["symbols"] if s["name"] == syms[(fn, "arm64")])
                    for sec in parsed["sections"]:
                        if sec["type"] == 4 and sec["info"] == tsec["idx"]:
                            for pos in range(0, len(sec["body"]), 24):
                                r_off, r_info, _ = struct.unpack_from("<QQq", sec["body"], pos)
                                r_type = r_info & 0xFFFFFFFF
                                tgt_off = sym_by_idx[r_info >> 32]["value"]
                                rel_words = (tgt_off - r_off) // 4
                                orig_w = struct.unpack_from("<I", tbuf, r_off)[0]
                                assert r_type in (282, 283)
                                struct.pack_into("<I", tbuf, r_off, (orig_w & 0xFC000000) | (rel_words & 0x03FFFFFF))
                    bp = os.path.join(d, f"{fn}_arm64.bin")
                    with open(bp, "wb") as bf:
                        bf.write(tbuf)
                    jit_lines.append(f'    {ty} {var} = ({ty})map_bin("{bp}", {len(tbuf)}, {entry_off});')
                setup_jit = "\n".join(jit_lines)

            c_lines = [
                "#include <stdint.h>",
                "#include <stdio.h>",
                "#include <stdlib.h>",
                "#include <time.h>",
                *fn_decls,
                "int main(void) {",
                setup_jit,
                "    struct timespec t0, t1;",
                "    clock_gettime(CLOCK_MONOTONIC, &t0);",
            ]
            for lbl, bc, fuel, w_val, w_ev, w_sp in cases:
                c_lines.append(f"    {{ const uint8_t p[] = {{ {_c_bytes(bc)} }};")
                c_lines.append(f'      if ({f_val}(p, {len(bc)}) != {w_val}ULL) {{ fprintf(stderr, "FAIL validate {lbl}\\n"); return 1; }}')
                c_lines.append(f'      if ({f_ev}(p, {len(bc)}, {fuel}) != {w_ev}ULL) {{ fprintf(stderr, "FAIL eval {lbl}\\n"); return 1; }}')
                c_lines.append(f'      if ({f_sp}(p, {len(bc)}, {fuel}) != {w_sp}ULL) {{ fprintf(stderr, "FAIL spend {lbl}\\n"); return 1; }}')
                c_lines.append("    }")
            c_lines.extend([
                "    clock_gettime(CLOCK_MONOTONIC, &t1);",
                "    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;",
                f'    fprintf(stderr, "stack_vm_native ({host_arch}): {len(cases)} scripts ({3 * len(cases)} native checks) OK in %.3f ms\\n", ms);',
                '    puts("stack_vm_native: OK");',
                "    return 0;",
                "}",
            ])

            c_path = os.path.join(d, "run_stack_vm.c")
            exe_path = os.path.join(d, "run_stack_vm")
            with open(c_path, "w", encoding="utf-8") as cf:
                cf.write("\n".join(c_lines))
            link_objs = [objs[(fn, host_arch)] for fn in fns] if IS_LINUX_X86 else []
            subprocess.run(["cc", "-O2", c_path] + link_objs + ["-o", exe_path], check=True)
            r = subprocess.run([exe_path], check=True, capture_output=True, text=True)
            self.assertEqual(r.stdout.strip(), "stack_vm_native: OK")
            if r.stderr.strip():
                sys.stderr.write(r.stderr)


if __name__ == "__main__":
    unittest.main()
