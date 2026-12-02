#!/usr/bin/env python3
"""Causal and native-execution test suite for the linear-time Thompson NFA Regex VM
(`proof-core/examples/regex/regex_vm.ode`).

Verifies all 5 exported kernels (`regex_prog_valid`, `regex_eps_step`,
`regex_char_step`, `regex_sets_equal`, `regex_has_match`) under both Lean 4
`odeverify` and standalone Rust `ode-verify2` on both x86-64 and AArch64 with
identical nameless contract IDs across architectures, and runs the compiled
machine code natively on x86-64 Linux and Apple Silicon AArch64—including
epsilon cycles and the classic ReDoS `(a?){25}a{25}` linear-time test.
"""
import concurrent.futures
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LANG = os.path.join(ROOT, "lang")
KCHECK = os.path.join(ROOT, "kcheck")
SRC = os.path.join(HERE, "examples", "regex", "regex_vm.ode")

for p in (HERE, LANG, KCHECK):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
IS_MAC_ARM = platform.system() == "Darwin" and platform.machine() in ("arm64", "aarch64")

EXPECTED_CONTRACTS = {
    "regex_prog_valid": "wx4t7falqn2yggnbpuzpq4vvz37fmjuabzaxtle3zvvz5e6mp4cq",
    "regex_eps_step":   "p5dzw35oh46syat5fmhqszs7iqoseih55q6rjp5iqt3sziov4jyq",
    "regex_char_step":  "j65c5kqjhfuzyxdpgvzvj3asmbpb67xqy6ms6hixcie6sywosdbq",
    "regex_sets_equal": "zj64tus2xuyi2ygyjvxattujhji4oplpvl2ypgfcengkxogckwnq",
    "regex_has_match":  "3ui5lp64hmwawzeohuesqwld26elyto4u2lvv7pqnotfltxbbdsq",
}

OP_MATCH, OP_CHAR, OP_ANY, OP_RANGE, OP_NOT_CHAR, OP_JMP, OP_SPLIT = range(7)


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


def _encode_prog(insns):
    out = bytearray()
    for op, a, b, nxt in insns:
        out.extend((op, a, b, nxt))
    return bytes(out)


def _build_redos_nfa(k=25):
    """Build Thompson NFA for `(a?){k}a{k}` (3*k + 1 states, ReDoS killer for backtrackers)."""
    insns = []
    # k optional `a?`: state 2*i = SPLIT(2*i+1, 2*i+2), state 2*i+1 = CHAR('a', 2*i+2)
    for i in range(k):
        insns.append((OP_SPLIT, 2 * i + 1, 2 * i + 2, 0))
        insns.append((OP_CHAR, ord("a"), 0, 2 * i + 2))
    # k mandatory `a`: state 2*k + j = CHAR('a', 2*k + j + 1)
    base = 2 * k
    for j in range(k):
        insns.append((OP_CHAR, ord("a"), 0, base + j + 1))
    insns.append((OP_MATCH, 0, 0, 0))
    return _encode_prog(insns), len(insns)


def _build_test_programs():
    progs = []
    # 1. Exact literal "hello"
    hello = [
        (OP_CHAR, ord("h"), 0, 1),
        (OP_CHAR, ord("e"), 0, 2),
        (OP_CHAR, ord("l"), 0, 3),
        (OP_CHAR, ord("l"), 0, 4),
        (OP_CHAR, ord("o"), 0, 5),
        (OP_MATCH, 0, 0, 0),
    ]
    progs.append(("literal_hello", _encode_prog(hello), len(hello), [
        (b"hello", 1), (b"hell", 0), (b"helloo", 0), (b"hxllo", 0), (b"", 0),
    ]))

    # 2. Alternation "cat|dog|bird"
    alt = [
        (OP_SPLIT, 1, 4, 0),       # 0
        (OP_CHAR, ord("c"), 0, 2), # 1
        (OP_CHAR, ord("a"), 0, 3), # 2
        (OP_CHAR, ord("t"), 0, 12),# 3
        (OP_SPLIT, 5, 8, 0),       # 4
        (OP_CHAR, ord("d"), 0, 6), # 5
        (OP_CHAR, ord("o"), 0, 7), # 6
        (OP_CHAR, ord("g"), 0, 12),# 7
        (OP_CHAR, ord("b"), 0, 9), # 8
        (OP_CHAR, ord("i"), 0, 10),# 9
        (OP_CHAR, ord("r"), 0, 11),# 10
        (OP_CHAR, ord("d"), 0, 12),# 11
        (OP_MATCH, 0, 0, 0),       # 12
    ]
    progs.append(("alt_cat_dog_bird", _encode_prog(alt), len(alt), [
        (b"cat", 1), (b"dog", 1), (b"bird", 1), (b"", 0), (b"ca", 0), (b"dogs", 0), (b"bat", 0),
    ]))

    # 3. Quantifiers "a+b*c?"
    quant = [
        (OP_CHAR, ord("a"), 0, 1), # 0: first 'a'
        (OP_SPLIT, 0, 2, 0),       # 1: loop back for a+ or advance
        (OP_SPLIT, 3, 4, 0),       # 2: b* loop or advance
        (OP_CHAR, ord("b"), 0, 2), # 3: 'b' -> 2
        (OP_SPLIT, 5, 6, 0),       # 4: optional 'c'
        (OP_CHAR, ord("c"), 0, 6), # 5: 'c' -> 6
        (OP_MATCH, 0, 0, 0),       # 6
    ]
    progs.append(("quant_ap_bs_cq", _encode_prog(quant), len(quant), [
        (b"a", 1), (b"aaa", 1), (b"abbb", 1), (b"ac", 1), (b"aabbc", 1),
        (b"", 0), (b"b", 0), (b"c", 0), (b"aba", 0), (b"acc", 0),
    ]))

    # 4. Ranges & NOT_CHAR: "[a-z][0-9]+[^0-9]"
    cls = [
        (OP_RANGE, ord("a"), ord("z"), 1), # 0
        (OP_RANGE, ord("0"), ord("9"), 2), # 1
        (OP_SPLIT, 1, 3, 0),               # 2
        (OP_NOT_CHAR, ord("0"), 0, 4),     # 3 (non-'0' char via NOT_CHAR)
        (OP_ANY, 0, 0, 5),                 # 4 (any trailing byte)
        (OP_MATCH, 0, 0, 0),               # 5
    ]
    progs.append(("class_range_notchar_any", _encode_prog(cls), len(cls), [
        (b"a0x!", 1), (b"z987!?", 1), (b"m51.", 1),
        (b"A0x!", 0), (b"a00!", 0), (b"a0x", 0), (b"a0x!!", 0),
    ]))

    # 5. Epsilon cycle "(a*)*b": SPLIT(1,4), SPLIT(2,3), CHAR('a',1), JMP(0), CHAR('b',5), MATCH
    cyc = [
        (OP_SPLIT, 1, 4, 0),       # 0
        (OP_SPLIT, 2, 3, 0),       # 1
        (OP_CHAR, ord("a"), 0, 1), # 2
        (OP_JMP, 0, 0, 0),         # 3 (epsilon cycle back to 0!)
        (OP_CHAR, ord("b"), 0, 5), # 4
        (OP_MATCH, 0, 0, 0),       # 5
    ]
    progs.append(("epsilon_cycle_astar_star_b", _encode_prog(cyc), len(cyc), [
        (b"b", 1), (b"ab", 1), (b"aaaaab", 1), (b"", 0), (b"aaaaa", 0), (b"bb", 0),
    ]))

    # 6. Classic ReDoS exponential-backtracking killer: (a?){25}a{25} (76 states)
    redos_b, redos_n = _build_redos_nfa(25)
    progs.append(("redos_aopt25_a25", redos_b, redos_n, [
        (b"a" * 25, 1), (b"a" * 37, 1), (b"a" * 50, 1),
        (b"a" * 24, 0), (b"a" * 51, 0), (b"a" * 24 + b"b", 0), (b"a" * 25 + b"b", 0),
    ]))
    return progs


class RegexVmTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
    def test_regex_vm_dual_verify_and_native_execution(self):
        self.assertTrue(os.path.isfile(SRC))
        fns = list(EXPECTED_CONTRACTS.keys())
        with tempfile.TemporaryDirectory(prefix="ode_regex_") as d:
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
            progs = _build_test_programs()

            # Invalid bytecode adversarial cases (all MUST return 0 from regex_prog_valid)
            invalid_progs = [
                ("bad_nstates_zero", b"\x00\x00\x00\x00", 0),
                ("bad_truncated_pn", _encode_prog([(OP_MATCH, 0, 0, 0)])[:3], 1),
                ("bad_unknown_op7", _encode_prog([(7, 0, 0, 0)]), 1),
                ("bad_char_oob_nxt", _encode_prog([(OP_CHAR, 97, 0, 2), (OP_MATCH, 0, 0, 0)]), 2),
                ("bad_range_inverted", _encode_prog([(OP_RANGE, ord("z"), ord("a"), 1), (OP_MATCH, 0, 0, 0)]), 2),
                ("bad_jmp_oob", _encode_prog([(OP_JMP, 2, 0, 0), (OP_MATCH, 0, 0, 0)]), 2),
                ("bad_split_oob_b", _encode_prog([(OP_SPLIT, 1, 5, 0), (OP_MATCH, 0, 0, 0)]), 2),
            ]

            def c_bytes(b):
                return ", ".join(str(x) for x in b) if b else "0"

            fn_decls = []
            if IS_LINUX_X86:
                f_valid = syms[("regex_prog_valid", host_arch)]
                f_eps = syms[("regex_eps_step", host_arch)]
                f_chr = syms[("regex_char_step", host_arch)]
                f_eq = syms[("regex_sets_equal", host_arch)]
                f_mat = syms[("regex_has_match", host_arch)]
                fn_decls = [
                    f"extern uint64_t {f_valid}(const uint8_t*, uint64_t, uint64_t);",
                    f"extern void {f_eps}(const uint8_t*, uint64_t, uint64_t, const uint8_t*, uint8_t*);",
                    f"extern void {f_chr}(const uint8_t*, uint64_t, uint64_t, const uint8_t*, uint64_t, uint8_t*);",
                    f"extern uint64_t {f_eq}(const uint8_t*, const uint8_t*, uint64_t);",
                    f"extern uint64_t {f_mat}(const uint8_t*, uint64_t, uint64_t, const uint8_t*);",
                ]
                setup_jit = ""
            else:
                # Apple Silicon macOS: map raw ELF64 `.text` sections into JIT RX pages with resolved bl relocs
                f_valid, f_eps, f_chr, f_eq, f_mat = "f_valid", "f_eps", "f_chr", "f_eq", "f_mat"
                fn_decls = [
                    "#include <sys/mman.h>",
                    "#include <libkern/OSCacheControl.h>",
                    "#include <pthread.h>",
                    "typedef uint64_t (*valid_t)(const uint8_t*, uint64_t, uint64_t);",
                    "typedef void (*eps_t)(const uint8_t*, uint64_t, uint64_t, const uint8_t*, uint8_t*);",
                    "typedef void (*chr_t)(const uint8_t*, uint64_t, uint64_t, const uint8_t*, uint64_t, uint8_t*);",
                    "typedef uint64_t (*eq_t)(const uint8_t*, const uint8_t*, uint64_t);",
                    "typedef uint64_t (*mat_t)(const uint8_t*, uint64_t, uint64_t, const uint8_t*);",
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
                # Patch internal AArch64 CALL26/JUMP26 relocations directly into flat `.text` blobs
                import struct
                jit_lines = []
                for var, fn, ty in [
                    ("f_valid", "regex_prog_valid", "valid_t"),
                    ("f_eps", "regex_eps_step", "eps_t"),
                    ("f_chr", "regex_char_step", "chr_t"),
                    ("f_eq", "regex_sets_equal", "eq_t"),
                    ("f_mat", "regex_has_match", "mat_t"),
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
                "#include <string.h>",
                "#include <time.h>",
                *fn_decls,
                "static uint64_t run_nfa("
                + ("void" if IS_LINUX_X86 else "valid_t f_valid, eps_t f_eps, chr_t f_chr, eq_t f_eq, mat_t f_mat")
                + ") { return 0; }",
                "int main(void) {",
                setup_jit,
                "    struct timespec t0, t1;",
                "    clock_gettime(CLOCK_MONOTONIC, &t0);",
            ]
            # Helper macro for running a full Thompson NFA match using the 5 verified kernels
            c_lines.extend([
                f"#define RUN_MATCH(PBUF, PLEN, NS, INP, ILEN, OUT) do {{ \\",
                f"    uint8_t ba[256], bb[256]; memset(ba, 0, 256); ba[0] = 1; \\",
                f"    uint8_t *cur = ba, *nxt = bb; \\",
                f"    for (uint64_t r = 0; r < (NS); r++) {{ {f_eps}((PBUF), (PLEN), (NS), cur, nxt); "
                f"if ({f_eq}(cur, nxt, (NS))) break; uint8_t *t = cur; cur = nxt; nxt = t; }} \\",
                f"    for (uint64_t idx = 0; idx < (ILEN); idx++) {{ \\",
                f"        {f_chr}((PBUF), (PLEN), (NS), cur, (INP)[idx], nxt); \\",
                f"        uint8_t *t = cur; cur = nxt; nxt = t; \\",
                f"        for (uint64_t r = 0; r < (NS); r++) {{ {f_eps}((PBUF), (PLEN), (NS), cur, nxt); "
                f"if ({f_eq}(cur, nxt, (NS))) break; uint8_t *t2 = cur; cur = nxt; nxt = t2; }} \\",
                f"    }} \\",
                f"    (OUT) = {f_mat}((PBUF), (PLEN), (NS), cur); \\",
                f"}} while (0)",
            ])

            # Invalid bytecode checks
            for lbl, pb, ns in invalid_progs:
                c_lines.append(f"    {{ const uint8_t p[] = {{ {c_bytes(pb)} }}; "
                               f'if ({f_valid}(p, {len(pb)}, {ns}) != 0) {{ fprintf(stderr, "FAIL {lbl}\\n"); return 1; }} }}')

            # Valid regexes + all positive/negative inputs (including ReDoS!)
            total_matches = 0
            for plbl, pb, ns, vecs in progs:
                c_lines.append(f"    {{ const uint8_t p[] = {{ {c_bytes(pb)} }};")
                c_lines.append(f'      if ({f_valid}(p, {len(pb)}, {ns}) != 1) {{ fprintf(stderr, "FAIL valid {plbl}\\n"); return 1; }}')
                for vi, (inp, exp) in enumerate(vecs):
                    total_matches += 1
                    c_lines.append(
                        f"      {{ const uint8_t s[] = {{ {c_bytes(inp)} }}; uint64_t got = 99; "
                        f"RUN_MATCH(p, {len(pb)}, {ns}, s, {len(inp)}, got); "
                        f'if (got != {exp}ULL) {{ fprintf(stderr, "FAIL {plbl}[{vi}] got=%llu want={exp}\\n", (unsigned long long)got); return 1; }} }}'
                    )
                c_lines.append("    }")

            # Direct sets_equal negative control
            c_lines.append(
                f"    {{ uint8_t x[8] = {{1,0,1,0,0,1,0,1}}, y[8] = {{1,0,1,0,0,1,0,0}}; "
                f'if ({f_eq}(x, x, 8) != 1 || {f_eq}(x, y, 8) != 0) {{ fprintf(stderr, "FAIL sets_equal\\n"); return 1; }} }}'
            )
            c_lines.extend([
                "    clock_gettime(CLOCK_MONOTONIC, &t1);",
                "    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;",
                f'    fprintf(stderr, "regex_vm_native ({host_arch}): {len(progs)} NFAs, {total_matches} matches (incl. ReDoS 76-state), {len(invalid_progs)} invalid bytecodes OK in %.3f ms\\n", ms);',
                '    puts("regex_vm_native: OK");',
                "    return 0;",
                "}",
            ])

            c_path = os.path.join(d, "run_regex.c")
            exe_path = os.path.join(d, "run_regex")
            with open(c_path, "w", encoding="utf-8") as cf:
                cf.write("\n".join(c_lines))
            link_objs = [objs[(fn, host_arch)] for fn in fns] if IS_LINUX_X86 else []
            subprocess.run(["cc", "-O2", c_path] + link_objs + ["-o", exe_path], check=True)
            r = subprocess.run([exe_path], check=True, capture_output=True, text=True)
            self.assertEqual(r.stdout.strip(), "regex_vm_native: OK")
            if r.stderr.strip():
                sys.stderr.write(r.stderr)


if __name__ == "__main__":
    unittest.main()
