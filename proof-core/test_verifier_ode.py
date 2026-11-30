#!/usr/bin/env pypy3
"""Verify the cross-platform Verifier-in-Ode building blocks (`examples/verifier/arith_x86.ode`,
`arith_arm64.ode`, and `arith.spec`) on both x86-64 and AArch64 under the Lean 4 soundness
theorem, check false-code and false-contract controls, and execute the verified AArch64
functions on hardware where available.

    pypy3 test_verifier_ode.py        (Lean tests skipped without `lake`; hardware run on AArch64)
"""
import glob, os, platform, re, shutil, struct, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
VER = os.path.join(HERE, "examples", "verifier")
sys.path[:0] = [HERE, os.path.join(ROOT, "lang"), os.path.join(ROOT, "arm64"),
                os.path.join(ROOT, "core")]
import built, obj as aobj, ode_audit, ode_tool, odec

ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
SPEC_PATH = os.path.join(VER, "arith.spec")
X86_PATH = os.path.join(VER, "arith_x86.ode")
ARM_PATH = os.path.join(VER, "arith_arm64.ode")
HL_PATH = os.path.join(VER, "verifier_hl.ode")
STAGE3_PATH = os.path.join(VER, "verifier_stage3.ode")
STD_DIR = os.path.join(ROOT, "std")
IS_MAC_ARM64 = platform.system() == "Darwin" and ARM_MACHINE


def once(old, new):
    def edit(text):
        assert text.count(old) == 1, f"expected 1 occurrence of {old!r}, got {text.count(old)}"
        return text.replace(old, new, 1)
    return edit


NATIVE_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint64_t v_row_contradicts_arm64(const uint8_t *coeffs, uint64_t n, uint64_t pos, uint64_t neg);
void v_row_sum16_arm64(uint32_t *out, const uint32_t *a, const uint32_t *b);
uint64_t v_bytes_eq_arm64(const uint8_t *a, const uint8_t *b, uint64_t n);

int main(void) {
    uint8_t z[16] = {0};
    uint8_t nz[16] = {0}; nz[9] = 1;
    // 1. row_contradicts: all zero + pos < neg -> 1; non-zero or pos >= neg -> 0
    if (v_row_contradicts_arm64(z, 16, 3, 5) != 1) return 1;
    if (v_row_contradicts_arm64(z, 0, 0, 1) != 1) return 2;
    if (v_row_contradicts_arm64(z, 16, 5, 5) != 0) return 3;
    if (v_row_contradicts_arm64(z, 16, 9, 5) != 0) return 4;
    if (v_row_contradicts_arm64(nz, 16, 3, 5) != 0) return 5;
    if (v_row_contradicts_arm64(nz, 9, 3, 5) != 1) return 6;

    // 2. row_sum16: 16-lane 32-bit wrapping addition
    uint32_t a[16], b[16], out[16];
    for (uint32_t i = 0; i < 16; i++) {
        a[i] = 0xFFFFFFF8u + i;
        b[i] = 10u + 3u * i;
    }
    v_row_sum16_arm64(out, a, b);
    for (uint32_t i = 0; i < 16; i++) {
        if (out[i] != (uint32_t)(a[i] + b[i])) return 7;
    }

    // 3. bytes_eq: exact byte-slice equality
    uint8_t p[16], q[16];
    for (int i = 0; i < 16; i++) p[i] = q[i] = (uint8_t)(i * 17 + 3);
    if (v_bytes_eq_arm64(p, q, 0) != 1) return 8;
    if (v_bytes_eq_arm64(p, q, 16) != 1) return 9;
    q[15] ^= 1;
    if (v_bytes_eq_arm64(p, q, 16) != 0) return 10;
    if (v_bytes_eq_arm64(p, q, 15) != 1) return 11;

    printf("verifier_ode_arm64: 11 checks OK\n");
    return 0;
}
"""


@unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
class VerifierInOde(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        built.built("odeverify")
        built.built("odeprove")

    def test_all_6_cross_platform_verifier_functions_shown(self):
        cases = [
            (X86_PATH, "row_contradicts", "v_row_contradicts_x86"),
            (X86_PATH, "row_sum16",       "v_row_sum16_x86"),
            (X86_PATH, "bytes_eq",        "v_bytes_eq_x86"),
            (ARM_PATH, "row_contradicts", "v_row_contradicts_arm64"),
            (ARM_PATH, "row_sum16",       "v_row_sum16_arm64"),
            (ARM_PATH, "bytes_eq",        "v_bytes_eq_arm64"),
        ]
        for src, fn, sym in cases:
            with self.subTest(sym=sym):
                resp = ode_tool.handle_request({"cmd": "check", "source": src, "spec": SPEC_PATH, "fn": [fn]})
                self.assertTrue(resp["ok"], f"{sym} failed: {resp}")
                self.assertEqual(resp["result"]["verdict"], "shown")

    def test_mutated_verifier_code_is_refused(self):
        mutations = [
            (X86_PATH, "row_contradicts", "flip ult -> uge",
             once("  cmp pos, neg\n  if ult {", "  cmp pos, neg\n  if uge {")),
            (ARM_PATH, "row_contradicts", "flip ult -> uge",
             once("  cmp pos, neg\n  if ult {", "  cmp pos, neg\n  if uge {")),
            (X86_PATH, "row_sum16", "vpaddd -> vpxord",
             once("  vpaddd zmm0, zmm0, zmm1", "  vpxord zmm0, zmm0, zmm1")),
            (ARM_PATH, "row_sum16", "add -> eor",
             once("  add va.4s, va.4s, vb.4s", "  eor va.16b, va.16b, vb.16b")),
            (X86_PATH, "bytes_eq", "return 1 on mismatch",
             once("    cmp r8, r9\n    if ne {\n      res := 0\n",
                  "    cmp r8, r9\n    if ne {\n      res := 1\n")),
            (ARM_PATH, "bytes_eq", "return 1 on mismatch",
             once("    cmp x6, x8\n    if ne {\n      res := 0\n",
                  "    cmp x6, x8\n    if ne {\n      res := 1\n")),
        ]
        for src, fn, what, mutate in mutations:
            with self.subTest(src=os.path.basename(src), fn=fn, what=what):
                with tempfile.TemporaryDirectory() as d:
                    p = os.path.join(d, "mut.ode")
                    with open(src) as f:
                        text = mutate(f.read())
                    with open(p, "w") as f:
                        f.write(text)
                    resp = ode_tool.handle_request({"cmd": "check", "source": p, "spec": SPEC_PATH, "fn": [fn]})
                    self.assertFalse(resp["ok"], f"mutated verifier code accepted ({what}): {resp}")

    @unittest.skipUnless(ARM_MACHINE and shutil.which("clang"),
                         "an AArch64 processor and clang are needed")
    def test_arm64_verifier_functions_run_on_hardware(self):
        with tempfile.TemporaryDirectory() as d:
            asm_lines = [
                "#ifdef __APPLE__",
                "#define SYM(x) _##x",
                "#else",
                "#define SYM(x) x",
                "#endif",
                ".text",
            ]
            for fn, sym in (
                ("row_contradicts", "v_row_contradicts_arm64"),
                ("row_sum16",       "v_row_sum16_arm64"),
                ("bytes_eq",        "v_bytes_eq_arm64"),
            ):
                obj_p = os.path.join(d, sym + ".o")
                odec.build(ARM_PATH, fn, obj_p)
                words, _ = aobj.words(obj_p, sym)
                asm_lines += [".p2align 2", f".globl SYM({sym})", f"SYM({sym}):"]
                for w in words:
                    asm_lines.append(f"  .word 0x{int.from_bytes(w, 'little'):08x}")
            asm_p = os.path.join(d, "ver.S")
            c_p = os.path.join(d, "run.c")
            exe_p = os.path.join(d, "run")
            with open(asm_p, "w") as f:
                f.write("\n".join(asm_lines) + "\n")
            with open(c_p, "w") as f:
                f.write(NATIVE_C)
            subprocess.run(["clang", "-O1", "-o", exe_p, c_p, asm_p],
                           check=True, capture_output=True)
            r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
            self.assertEqual(r.stdout.strip(), "verifier_ode_arm64: 11 checks OK")

    def test_hl_verifier_stage2_dual_verify_and_native_x86(self):
        """All 8 Verifier-in-Ode Stage 2 kernels in `verifier_hl.ode` pass `--verifier both`
        (Lean `odeverify` + standalone pure-Python `verify2.py`) on BOTH x86-64 and AArch64,
        share identical contract IDs on all 7 portable kernels, and pass native C tests."""
        odeverify = os.path.join(HERE, ".lake", "build", "bin", "odeverify")
        if not os.path.isfile(odeverify):
            self.skipTest("odeverify binary not built")
        portable = [
            "v_all_zero", "v_row_contradicts", "v_bytes_eq",
            "v_plain_match", "v_step_ok", "v_parse_u64", "v_tag_kind",
        ]
        all_fns = portable + ["v_row_sum16"]
        cids = {}
        x86_objs = {}
        x86_syms = {}
        with tempfile.TemporaryDirectory() as d:
            for fn in all_fns:
                for target in ("x86_64", "arm64"):
                    out_o = os.path.join(d, f"{fn}_{target}.o")
                    out_p = os.path.join(d, f"{fn}_{target}.proof")
                    res = ode_audit.pack_verified(
                        HL_PATH, None, out_o, out_p,
                        fn_name=fn, target=target, c_abi=True,
                        stores=[STD_DIR], verifier="both",
                    )
                    self.assertEqual(res["verdict"], "shown", (fn, target, res))
                    self.assertEqual(list(res["verifiers"].keys()), ["odeverify", "verify2"])
                    cids[(fn, target)] = res["contract_b32"]
                    if target == "x86_64":
                        x86_objs[fn] = out_o
                        x86_syms[fn] = res["symbol"]
            for fn in portable:
                self.assertEqual(
                    cids[(fn, "x86_64")], cids[(fn, "arm64")],
                    f"cross-arch contract hash mismatch on {fn}",
                )
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if IS_LINUX_X86 and cc:
                with open("/proc/cpuinfo", "r", encoding="utf-8") as ci:
                    has_avx512 = "avx512f" in ci.read()
                run_fns = all_fns if has_avx512 else portable
                avx_decl = (
                    "void " + x86_syms["v_row_sum16"] + "(uint32_t *, const uint32_t *, const uint32_t *);"
                    if has_avx512 else ""
                )
                avx_body = (
                    "_Alignas(64) uint32_t a[16], b[16], out[16];\n"
                    "    for (uint32_t k = 0; k < 16; k++) { a[k] = k * 100U; b[k] = 7U + k; }\n"
                    "    " + x86_syms["v_row_sum16"] + "(out, a, b);\n"
                    "    for (uint32_t k = 0; k < 16; k++) CHK(out[k] == a[k] + b[k]);"
                    if has_avx512 else ""
                )
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
uint64_t {x86_syms["v_all_zero"]}(const uint8_t *, uint64_t);
uint64_t {x86_syms["v_row_contradicts"]}(const uint8_t *, uint64_t, uint64_t, uint64_t);
uint64_t {x86_syms["v_bytes_eq"]}(const uint8_t *, const uint8_t *, uint64_t);
uint64_t {x86_syms["v_plain_match"]}(const uint8_t *, const uint8_t *, uint64_t, uint64_t, uint64_t);
uint64_t {x86_syms["v_step_ok"]}(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t {x86_syms["v_parse_u64"]}(const uint8_t *, uint64_t);
uint64_t {x86_syms["v_tag_kind"]}(const uint8_t *, uint64_t);
{avx_decl}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
    uint8_t z[4] = {{0, 0, 0, 0}}, nz[4] = {{0, 0, 1, 0}};
    CHK({x86_syms["v_all_zero"]}(z, 0) == 1);
    CHK({x86_syms["v_all_zero"]}(z, 4) == 1);
    CHK({x86_syms["v_all_zero"]}(nz, 4) == 0);
    CHK({x86_syms["v_row_contradicts"]}(z, 4, 3, 5) == 1);
    CHK({x86_syms["v_row_contradicts"]}(z, 4, 5, 5) == 0);
    CHK({x86_syms["v_row_contradicts"]}(nz, 4, 3, 5) == 0);
    CHK({x86_syms["v_bytes_eq"]}((const uint8_t *)"place", (const uint8_t *)"place", 5) == 1);
    CHK({x86_syms["v_bytes_eq"]}((const uint8_t *)"place", (const uint8_t *)"placx", 5) == 0);
    CHK({x86_syms["v_plain_match"]}(z, z, 4, 10, 12) == 1);
    CHK({x86_syms["v_plain_match"]}(z, z, 4, 13, 12) == 0);
    CHK({x86_syms["v_plain_match"]}(z, nz, 4, 10, 12) == 0);
    CHK({x86_syms["v_step_ok"]}(0, 1, 2, 3, 1, 5) == 1);
    CHK({x86_syms["v_step_ok"]}(5, 1, 2, 3, 1, 5) == 0);
    CHK({x86_syms["v_step_ok"]}(0, 0, 2, 3, 1, 5) == 0);
    CHK({x86_syms["v_step_ok"]}(0, 1, 2, 3, 0, 5) == 0);
    const uint64_t ERR = 1152921504606846976ULL;
    CHK({x86_syms["v_parse_u64"]}((const uint8_t *)"", 0) == ERR);
    CHK({x86_syms["v_parse_u64"]}((const uint8_t *)"0", 1) == 0);
    CHK({x86_syms["v_parse_u64"]}((const uint8_t *)"12345678901234567", 17) == 12345678901234567ULL);
    CHK({x86_syms["v_parse_u64"]}((const uint8_t *)"720575940379279360", 18) == ERR);
    CHK({x86_syms["v_parse_u64"]}((const uint8_t *)"12a3", 4) == ERR);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"r", 1) == 1);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"s", 1) == 2);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"q", 1) == 3);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"t", 1) == 4);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"k", 1) == 5);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"for", 3) == 6);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"place", 5) == 7);
    CHK({x86_syms["v_tag_kind"]}((const uint8_t *)"bad", 3) == 0);
    {avx_body}
    puts("verifier_hl_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_hl.c")
                exe_p = os.path.join(d, "run_hl")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(
                    [cc, "-O1", "-o", exe_p, c_p] + [x86_objs[fn] for fn in run_fns],
                    check=True, capture_output=True, text=True,
                )
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_hl_x86: OK")

    def test_hl_verifier_stage3_dual_verify_and_native(self):
        """All 8 Verifier-in-Ode Stage 3 kernels (`verifier_stage3.ode`) pass `--verifier both`
        across x86-64 and AArch64, share identical contract IDs on all 6 portable kernels,
        and tokenize/parse a real `.proof` line + SIMD row ops natively on x86-64 and Apple M6."""
        odeverify = os.path.join(HERE, ".lake", "build", "bin", "odeverify")
        if not os.path.isfile(odeverify):
            self.skipTest("odeverify binary not built")
        portable = [
            "v_skip_spaces", "v_line_end", "v_token_end",
            "v_next_token_span", "v_parse_i64", "v_hex_byte",
        ]
        all_fns = portable + ["v_row_xor16", "v_row_2a_plus_b16"]
        cids, objs, syms = {}, {}, {}
        with tempfile.TemporaryDirectory() as d:
            for fn in all_fns:
                for tgt in ("x86_64", "arm64"):
                    out_o = os.path.join(d, f"{fn}_{tgt}.o")
                    out_p = os.path.join(d, f"{fn}_{tgt}.proof")
                    res = ode_audit.pack_verified(
                        STAGE3_PATH, None, out_o, out_p,
                        fn_name=fn, target=tgt, c_abi=True,
                        stores=[STD_DIR], verifier="both",
                    )
                    self.assertEqual(res["verdict"], "shown", (fn, tgt, res))
                    self.assertEqual(list(res["verifiers"].keys()), ["odeverify", "verify2"])
                    cids[(fn, tgt)] = res["contract_b32"]
                    objs[(fn, tgt)] = out_o
                    syms[(fn, tgt)] = res["symbol"]
            for fn in portable:
                self.assertEqual(
                    cids[(fn, "x86_64")], cids[(fn, "arm64")],
                    f"cross-arch contract hash mismatch on {fn}",
                )

            def stage3_c_body(p, run_simd):
                simd_block = (
                    f"_Alignas(64) uint32_t a[16], b[16], xo[16], co[16];\n"
                    f"    for (uint32_t k = 0; k < 16; k++) {{ a[k] = 10U + k; b[k] = 3U * k + 1U; }}\n"
                    f"    {p}v_row_xor16(xo, a, b);\n"
                    f"    {p}v_row_2a_plus_b16(co, a, b);\n"
                    f"    for (uint32_t k = 0; k < 16; k++) {{\n"
                    f"        CHK(xo[k] == (a[k] ^ b[k]));\n"
                    f"        CHK(co[k] == (a[k] + a[k] + b[k]));\n"
                    f"    }}\n"
                    if run_simd else ""
                )
                return f"""
    const char *line = "  r\\t1 0 -16 42\\n";
    uint64_t n = strlen(line);
    CHK({p}v_line_end((const uint8_t *)line, n, 0) == n - 1);
    uint64_t sp0 = {p}v_next_token_span((const uint8_t *)line, n, 0);
    CHK((sp0 & 0xFFFFFFFFULL) == 2 && (sp0 >> 32) == 3); /* "r" */
    uint64_t sp1 = {p}v_next_token_span((const uint8_t *)line, n, sp0 >> 32);
    CHK((sp1 & 0xFFFFFFFFULL) == 4 && (sp1 >> 32) == 5); /* "1" */
    uint64_t sp2 = {p}v_next_token_span((const uint8_t *)line, n, sp1 >> 32);
    CHK((sp2 & 0xFFFFFFFFULL) == 6 && (sp2 >> 32) == 7); /* "0" */
    uint64_t sp3 = {p}v_next_token_span((const uint8_t *)line, n, sp2 >> 32);
    uint64_t s3 = sp3 & 0xFFFFFFFFULL, e3 = sp3 >> 32;
    CHK(s3 == 8 && e3 == 11); /* "-16" */
    const uint64_t SBIT = 1ULL << 60, ERR = 1ULL << 61;
    CHK({p}v_parse_i64((const uint8_t *)(line + s3), e3 - s3) == (SBIT | 16ULL));
    uint64_t sp4 = {p}v_next_token_span((const uint8_t *)line, n, e3);
    uint64_t s4 = sp4 & 0xFFFFFFFFULL, e4 = sp4 >> 32;
    CHK(s4 == 12 && e4 == 14); /* "42" */
    CHK({p}v_parse_i64((const uint8_t *)(line + s4), e4 - s4) == 42ULL);
    CHK({p}v_parse_i64((const uint8_t *)"-", 1) == ERR);
    CHK({p}v_parse_i64((const uint8_t *)"", 0) == ERR);
    CHK({p}v_hex_byte('f', '9') == 0xF9);
    CHK({p}v_hex_byte('A', '0') == 0xA0);
    CHK({p}v_hex_byte('g', '0') == 256);
    {simd_block}
"""

            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if IS_LINUX_X86 and cc:
                with open("/proc/cpuinfo", "r", encoding="utf-8") as ci:
                    has_avx512 = "avx512f" in ci.read()
                run_fns = all_fns if has_avx512 else portable
                decls = "\n".join([
                    f'uint64_t {syms[("v_skip_spaces", "x86_64")]}(const uint8_t *, uint64_t, uint64_t);',
                    f'uint64_t {syms[("v_line_end", "x86_64")]}(const uint8_t *, uint64_t, uint64_t);',
                    f'uint64_t {syms[("v_token_end", "x86_64")]}(const uint8_t *, uint64_t, uint64_t);',
                    f'uint64_t {syms[("v_next_token_span", "x86_64")]}(const uint8_t *, uint64_t, uint64_t);',
                    f'uint64_t {syms[("v_parse_i64", "x86_64")]}(const uint8_t *, uint64_t);',
                    f'uint64_t {syms[("v_hex_byte", "x86_64")]}(uint64_t, uint64_t);',
                ] + ([
                    f'void {syms[("v_row_xor16", "x86_64")]}(uint32_t *, const uint32_t *, const uint32_t *);',
                    f'void {syms[("v_row_2a_plus_b16", "x86_64")]}(uint32_t *, const uint32_t *, const uint32_t *);',
                ] if has_avx512 else []))
                aliases = "\n".join(f'#define fn_{fn} {syms[(fn, "x86_64")]}' for fn in run_fns)
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
{decls}
{aliases}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
{stage3_c_body("fn_", has_avx512)}
    puts("verifier_stage3_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s3.c")
                exe_p = os.path.join(d, "run_s3")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(
                    [cc, "-O1", "-o", exe_p, c_p] + [objs[(fn, "x86_64")] for fn in run_fns],
                    check=True, capture_output=True, text=True,
                )
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage3_x86: OK")

            elif IS_MAC_ARM64 and shutil.which("clang"):
                def reloc_text(elf_path, sym_name):
                    with open(elf_path, "rb") as f:
                        b = f.read()
                    e_shoff = struct.unpack_from("<Q", b, 40)[0]
                    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", b, 58)
                    secs = [struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize) for i in range(e_shnum)]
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
                                if b[stro + nm:b.index(0, stro + nm)].decode("ascii", "replace") == sym_name:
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
                    return bytes(buf), eoff

                types = {
                    "v_skip_spaces": "uint64_t (*)(const uint8_t *, uint64_t, uint64_t)",
                    "v_line_end": "uint64_t (*)(const uint8_t *, uint64_t, uint64_t)",
                    "v_token_end": "uint64_t (*)(const uint8_t *, uint64_t, uint64_t)",
                    "v_next_token_span": "uint64_t (*)(const uint8_t *, uint64_t, uint64_t)",
                    "v_parse_i64": "uint64_t (*)(const uint8_t *, uint64_t)",
                    "v_hex_byte": "uint64_t (*)(uint64_t, uint64_t)",
                    "v_row_xor16": "void (*)(uint32_t *, const uint32_t *, const uint32_t *)",
                    "v_row_2a_plus_b16": "void (*)(uint32_t *, const uint32_t *, const uint32_t *)",
                }
                load_lines = []
                for fn in all_fns:
                    code, entry = reloc_text(objs[(fn, "arm64")], syms[(fn, "arm64")])
                    bp = os.path.join(d, f"{fn}.bin")
                    with open(bp, "wb") as bf:
                        bf.write(code)
                    ty = types[fn]
                    load_lines.append(
                        f'    {ty.replace("(*)", "(*fn_" + fn + ")")} = ({ty})load_jit("{bp}", {len(code)}, {entry});'
                    )
                loads = "\n".join(load_lines)
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
static void *load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = (uint8_t *)malloc(n);
    FILE *fp = fopen(path, "rb");
    if (!tmp || !fp || fread(tmp, 1, n, fp) != n) {{ fprintf(stderr, "read %s\\n", path); exit(2); }}
    fclose(fp);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) {{ perror("mmap"); exit(2); }}
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (uint8_t *)p + entry_off;
}}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
{loads}
{stage3_c_body("fn_", True)}
    puts("verifier_stage3_arm64: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s3_arm64.c")
                exe_p = os.path.join(d, "run_s3_arm64")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage3_arm64: OK")

    def test_hl_verifier_stage4_rsq_cert_dual_verify_and_native(self):
        """Stage 4: dual-verify all 9 pure High-Level Ode r/s/q certificate verifier kernels on both
        x86-64 and AArch64 (`--verifier both`), verify cross-arch contract hash identity, and
        execute real r/s/q proof blocks from Ode's own .proof files on Linux x86-64 and Apple M6."""
        src = os.path.join(HERE, "examples", "verifier", "verifier_stage4.ode")
        ode_tool = os.path.join(ROOT, "lang", "ode_tool.py")
        self.assertTrue(os.path.exists(src))
        portable = [
            "v_rsq_line_kind",
            "v_rsq_eol",
            "v_scan_rsq_block",
            "v_row_contradicts_at",
            "v_row_unit_add_match",
            "v_mul_mod32",
            "v_check_s_comb_coeff",
            "v_verify_rsq_unit_cert",
        ]
        all_fns = portable + ["v_row_2a_plus_2b16"]
        root_fns = [
            "v_rsq_line_kind",
            "v_scan_rsq_block",
            "v_check_s_comb_coeff",
            "v_verify_rsq_unit_cert",
            "v_row_2a_plus_2b16",
        ]

        with tempfile.TemporaryDirectory() as d:
            cids = {}
            syms = {}
            objs = {}
            prfs = {}
            for fn in all_fns:
                for tgt in ("x86_64", "arm64"):
                    obj_p = os.path.join(d, f"{fn}_{tgt}.o")
                    prf_p = os.path.join(d, f"{fn}_{tgt}.proof")
                    res = subprocess.run(
                        [sys.executable, ode_tool, "pack", src, "--fn", fn, "--target", tgt,
                         "--c-abi", "--verifier", "both", "--out", obj_p, "--proof", prf_p],
                        capture_output=True, text=True,
                    )
                    self.assertEqual(res.returncode, 0,
                                     f"Stage 4 pack failed ({fn}, {tgt}):\n{res.stdout}\n{res.stderr}")
                    self.assertIn("VERDICT:           shown", res.stdout)
                    self.assertIn("odeverify (shown), verify2 (shown)", res.stdout)
                    m = re.search(r"SYMBOL:\s+(ode_[a-z2-7]{52})", res.stdout)
                    self.assertIsNotNone(m, res.stdout)
                    syms[(fn, tgt)] = m.group(1)
                    cids[(fn, tgt)] = m.group(1)[4:]
                    objs[(fn, tgt)] = obj_p
                    prfs[(fn, tgt)] = prf_p
            for fn in portable:
                self.assertEqual(cids[(fn, "x86_64")], cids[(fn, "arm64")],
                                 f"Stage 4 cross-arch contract hash mismatch for {fn}")

            # Extract real r/s/q refutation blocks directly from Ode's own freshly generated .proof file!
            def parse_real_rsq_blocks(proof_path):
                with open(proof_path, "r", encoding="utf-8") as f:
                    lines = f.read().splitlines()
                blocks = []
                i = 0
                while i < len(lines):
                    if lines[i].startswith("r "):
                        start = i
                        rows = []
                        steps = []
                        while i < len(lines) and (lines[i].startswith("r ") or lines[i].startswith("s ")):
                            if lines[i].startswith("r "):
                                rows.append([int(x) for x in lines[i].split()[1:]])
                            else:
                                steps.append(tuple(int(x) for x in lines[i].split()[1:]))
                            i += 1
                        if i < len(lines) and lines[i] == "q":
                            raw = "\n".join(lines[start:i + 1]) + "\n"
                            blocks.append((raw.encode("ascii"), rows, steps))
                    i += 1
                return blocks

            own_blocks = parse_real_rsq_blocks(prfs[("v_verify_rsq_unit_cert", "x86_64")])
            self.assertGreater(len(own_blocks), 0, "expected real r/s/q blocks in own .proof")

            # Pick a real unit-weight (a=1, b=1, d=1, <= 16 vars, signed i32 coeffs) block from own .proof,
            # falling back to factory/verified/utf8_is_ascii_x86_64.proof if needed.
            unit_block = None
            for cand_blocks in (own_blocks, parse_real_rsq_blocks(os.path.join(ROOT, "factory", "verified", "utf8_is_ascii_x86_64.proof"))):
                for raw_b, r_rows, s_steps in cand_blocks:
                    if not r_rows or not s_steps:
                        continue
                    if all(a == 1 and b == 1 and div == 1 for _, a, _, b, div in s_steps):
                        # Project nonzero columns down to <= 16 lanes (preserving exact linear algebra)
                        nz_cols = sorted({c for row in r_rows for c in range(1, len(row)) if row[c] != 0})
                        if len(nz_cols) <= 15:
                            proj = []
                            ok_i32 = True
                            for row in r_rows:
                                c0 = row[0] if row else 0
                                vec = [c0] + [row[c] if c < len(row) else 0 for c in nz_cols]
                                vec += [0] * (16 - len(vec))
                                if any(v < -(1 << 31) or v >= (1 << 31) for v in vec):
                                    ok_i32 = False
                                proj.append(vec)
                            if ok_i32:
                                unit_block = (raw_b, proj, s_steps)
                                break
                if unit_block is not None:
                    break
            self.assertIsNotNone(unit_block, "expected a real unit-weight r/s/q block from Ode .proof")
            real_raw, real_init_rows, real_steps = unit_block

            # Build the derived rows table & steps buffer for the real proof block
            sim_rows = [list(r) for r in real_init_rows]
            for ia, _, ib, _, _ in real_steps:
                ra, rb = sim_rows[ia], sim_rows[ib]
                sim_rows.append([((ra[k] + rb[k]) & 0xFFFFFFFF) for k in range(16)])
            rows_bytes = b"".join(
                struct.pack("<16I", *[(v & 0xFFFFFFFF) for v in row]) for row in sim_rows
            )
            steps_bytes = b"".join(struct.pack("<II", ia, ib) for ia, _, ib, _, _ in real_steps)
            real_raw_hex = ", ".join(str(b) for b in real_raw)
            rows_hex = ", ".join(str(b) for b in rows_bytes)
            steps_hex = ", ".join(str(b) for b in steps_bytes)

            def stage4_c_body(p, run_simd):
                simd_block = ""
                if run_simd:
                    simd_block = f"""
    _Alignas(64) uint32_t va[16], vb[16], vout[16];
    for (int k = 0; k < 16; k++) {{ va[k] = (uint32_t)(k * 100 + 7); vb[k] = (uint32_t)(k * 50 + 3); }}
    {p}v_row_2a_plus_2b16(vout, va, vb);
    for (int k = 0; k < 16; k++) {{ CHK(vout[k] == (uint32_t)(2U * (va[k] + vb[k]))); }}
"""
                return f"""
    /* 1. Directive line tag classifier across all 256 byte values */
    for (uint64_t b = 0; b < 256; b++) {{
        uint64_t want = (b == 'r') ? 1 : (b == 's') ? 2 : (b == 'q') ? 3 :
                        (b == 't') ? 4 : (b == 'f') ? 5 : (b == 'p') ? 6 :
                        (b == 'n') ? 7 : (b == 'k') ? 8 : (b == 'd') ? 9 : 0;
        CHK({p}v_rsq_line_kind(b) == want);
    }}
    /* 2. Real r/s/q block structural scanner on Ode's own live .proof block */
    static const uint8_t real_blk[] = {{ {real_raw_hex} }};
    CHK({p}v_scan_rsq_block(real_blk, sizeof(real_blk), 0) == sizeof(real_blk));
    /* Truncated block (missing q) must fail with 2^32 */
    CHK({p}v_scan_rsq_block(real_blk, sizeof(real_blk) - 2, 0) == (1ULL << 32));
    /* Malformed directive tag ('x ...') must fail with 2^32 */
    const char *bad_blk = "r 0 1\\nx 1 2\\nq\\n";
    CHK({p}v_scan_rsq_block((const uint8_t *)bad_blk, strlen(bad_blk), 0) == (1ULL << 32));
    /* 3. Weighted Gomory/Fourier-Motzkin column verifier (s i wa j wb d) */
    CHK({p}v_check_s_comb_coeff(7, 3, 5, 4, 1, 41) == 1);      /* 3*7 + 4*5 = 1*41 */
    CHK({p}v_check_s_comb_coeff(7, 3, 5, 4, 1, 42) == 0);      /* wrong output */
    CHK({p}v_check_s_comb_coeff(0xFFFFFFFFU, 64, 64, 1, 1, 0) == 1); /* -1*64 + 64 == 0 (mod 2^32) */
    CHK({p}v_check_s_comb_coeff(10, 2, 4, 5, 4, 10) == 1);     /* (2*10 + 5*4) == 4*10 */
    /* 4. Self-verification of real multi-step r/s/q certificate from Ode's own .proof */
    uint8_t real_rows[] = {{ {rows_hex} }};
    uint8_t real_steps[] = {{ {steps_hex} }};
    uint64_t n_init = {len(real_init_rows)}ULL, n_steps = {len(real_steps)}ULL;
    CHK({p}v_verify_rsq_unit_cert(real_rows, sizeof(real_rows), real_steps, sizeof(real_steps), n_init, n_steps) == 1);
    /* Tamper A: corrupt 1 byte in final derived row -> must refuse (0) */
    real_rows[sizeof(real_rows) - 1] ^= 1;
    CHK({p}v_verify_rsq_unit_cert(real_rows, sizeof(real_rows), real_steps, sizeof(real_steps), n_init, n_steps) == 0);
    real_rows[sizeof(real_rows) - 1] ^= 1;
    /* Tamper B: forward/self reference a_idx == cur -> must refuse (0) */
    uint32_t saved_a = 0;
    memcpy(&saved_a, real_steps, 4);
    uint32_t bad_a = (uint32_t)n_init;
    memcpy(real_steps, &bad_a, 4);
    CHK({p}v_verify_rsq_unit_cert(real_rows, sizeof(real_rows), real_steps, sizeof(real_steps), n_init, n_steps) == 0);
    memcpy(real_steps, &saved_a, 4);
    /* Tamper C: synthetic 2-step cert whose final c0 == 0 (no contradiction) -> must refuse (0) */
    uint32_t non_contra[3][16];
    memset(non_contra, 0, sizeof(non_contra));
    non_contra[0][0] = 5; non_contra[0][1] = 1;
    non_contra[1][0] = (uint32_t)(-5); non_contra[1][1] = (uint32_t)(-1);
    /* sum: c0 = 0, c1 = 0 -> NOT a contradiction! */
    uint32_t nc_steps[2] = {{ 0, 1 }};
    CHK({p}v_verify_rsq_unit_cert((const uint8_t *)non_contra, sizeof(non_contra), (const uint8_t *)nc_steps, sizeof(nc_steps), 2, 1) == 0);
    /* Changing row 1's c0 to -6 makes sum c0 = -1, c1 = 0 -> valid contradiction! */
    non_contra[1][0] = (uint32_t)(-6);
    non_contra[2][0] = (uint32_t)(-1);
    CHK({p}v_verify_rsq_unit_cert((const uint8_t *)non_contra, sizeof(non_contra), (const uint8_t *)nc_steps, sizeof(nc_steps), 2, 1) == 1);
    {simd_block}
"""

            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if IS_LINUX_X86 and cc:
                with open("/proc/cpuinfo", "r", encoding="utf-8") as ci:
                    has_avx512 = "avx512f" in ci.read()
                run_roots = root_fns if has_avx512 else root_fns[:-1]
                decls = "\n".join([
                    f'uint64_t {syms[("v_rsq_line_kind", "x86_64")]}(uint64_t);',
                    f'uint64_t {syms[("v_scan_rsq_block", "x86_64")]}(const uint8_t *, uint64_t, uint64_t);',
                    f'uint64_t {syms[("v_check_s_comb_coeff", "x86_64")]}(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);',
                    f'uint64_t {syms[("v_verify_rsq_unit_cert", "x86_64")]}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, uint64_t, uint64_t);',
                ] + ([
                    f'void {syms[("v_row_2a_plus_2b16", "x86_64")]}(uint32_t *, const uint32_t *, const uint32_t *);',
                ] if has_avx512 else []))
                aliases = "\n".join(f'#define fn_{fn} {syms[(fn, "x86_64")]}' for fn in run_roots)
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
{decls}
{aliases}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
{stage4_c_body("fn_", has_avx512)}
    puts("verifier_stage4_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s4.c")
                exe_p = os.path.join(d, "run_s4")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(
                    [cc, "-O1", "-o", exe_p, c_p] + [objs[(fn, "x86_64")] for fn in run_roots],
                    check=True, capture_output=True, text=True,
                )
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage4_x86: OK")

            elif IS_MAC_ARM64 and shutil.which("clang"):
                def reloc_text(elf_path, sym_name):
                    with open(elf_path, "rb") as f:
                        b = f.read()
                    e_shoff = struct.unpack_from("<Q", b, 40)[0]
                    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", b, 58)
                    secs = [struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize) for i in range(e_shnum)]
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
                                if b[stro + nm:b.index(0, stro + nm)].decode("ascii", "replace") == sym_name:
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
                    return bytes(buf), eoff

                types = {
                    "v_rsq_line_kind": "uint64_t (*)(uint64_t)",
                    "v_scan_rsq_block": "uint64_t (*)(const uint8_t *, uint64_t, uint64_t)",
                    "v_check_s_comb_coeff": "uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)",
                    "v_verify_rsq_unit_cert": "uint64_t (*)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, uint64_t, uint64_t)",
                    "v_row_2a_plus_2b16": "void (*)(uint32_t *, const uint32_t *, const uint32_t *)",
                }
                load_lines = []
                for fn in root_fns:
                    code, entry = reloc_text(objs[(fn, "arm64")], syms[(fn, "arm64")])
                    bp = os.path.join(d, f"{fn}.bin")
                    with open(bp, "wb") as bf:
                        bf.write(code)
                    ty = types[fn]
                    load_lines.append(
                        f'    {ty.replace("(*)", "(*fn_" + fn + ")")} = ({ty})load_jit("{bp}", {len(code)}, {entry});'
                    )
                loads = "\n".join(load_lines)
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
static void *load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = (uint8_t *)malloc(n);
    FILE *fp = fopen(path, "rb");
    if (!tmp || !fp || fread(tmp, 1, n, fp) != n) {{ fprintf(stderr, "read %s\\n", path); exit(2); }}
    fclose(fp);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) {{ perror("mmap"); exit(2); }}
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (uint8_t *)p + entry_off;
}}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
{loads}
{stage4_c_body("fn_", True)}
    puts("verifier_stage4_arm64: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s4_arm64.c")
                exe_p = os.path.join(d, "run_s4_arm64")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage4_arm64: OK")

    def test_stage5_farkas_stream_dual_verified_and_self_checked(self):
        """Stage 5 (`examples/verifier/verifier_stage5.ode`): dual-verify the 8-fn portable
        exact-integer weighted Farkas + Gomory floor-cut (`s i wa j wb d`) multi-block stream
        verifier under Lean `odeverify` AND standalone Rust `ode-verify2` on both x86-64 and
        AArch64, reject mutated verifier implementations, and execute the compiled native
        machine code to self-check 200+ real `r`/`s`/`q` refutation blocks (including weighted
        and Gomory `d > 1` cuts) extracted directly from its own `.proof` file."""
        stage5_path = os.path.join(VER, "verifier_stage5.ode")
        with tempfile.TemporaryDirectory(prefix="ode_verifier_s5_") as d:
            objs, prfs, syms, cids = {}, {}, {}, {}
            for tgt in ("x86_64", "arm64"):
                obj_p = os.path.join(d, f"s5_{tgt}.o")
                prf_p = os.path.join(d, f"s5_{tgt}.proof")
                res = ode_audit.pack_verified(
                    stage5_path, None, obj_p, prf_p,
                    fn_name="v_verify_farkas_stream", target=tgt,
                    c_abi=True, stores=[STD_DIR], verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"stage5 ({tgt}) failed")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertEqual(res["verifiers"]["odeverify"]["output"], "shown")
                self.assertTrue(res["verifiers"]["verify2"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["output"].startswith("shown"))
                rep = ode_audit.audit_binary(
                    obj_p, prf_p, verifier="both", expect_contract=res["contract_b32"],
                )
                out = ode_audit.format_audit_report(rep)
                self.assertIn("VERIFIERS:         odeverify (shown), verify2 (shown)", out)
                self.assertIn("VERDICT:           shown", out)
                objs[tgt] = obj_p
                prfs[tgt] = prf_p
                syms[tgt] = res["symbol"]
                cids[tgt] = res["contract_b32"]

            # Identical nameless content-addressed contract across x86-64 and AArch64
            self.assertEqual(cids["x86_64"], cids["arm64"])

            # Verifier negative controls: 3 semantic mutations to Stage 5 MUST be refused
            with open(stage5_path, "r", encoding="utf-8") as sf:
                orig_s5 = sf.read()
            bad_muts = [
                ("weaken Gomory upper bound",
                 once("    if lhs >= rhs + s_d { return 0 }",
                      "    if lhs > rhs + s_d { return 0 }")),
                ("accept c0 == 0 as contradiction",
                 once("    if rows.u32(base) < sign32 { return 0 }",
                      "    if rows.u32(base) == 1 { return 0 }")),
                ("drop non-16-byte descriptor check",
                 once("    if (dn & 15) != 0 { return 0 }",
                      "    if dn == 1 { return 0 }")),
            ]
            for label, fn_edit in bad_muts:
                with self.subTest(mutation=label):
                    mp = os.path.join(d, "bad_s5.ode")
                    with open(mp, "w", encoding="utf-8") as mf:
                        mf.write(fn_edit(orig_s5))
                    resp = ode_tool.handle_request({
                        "cmd": "check", "source": mp,
                        "fn": ["v_verify_farkas_stream"], "target": "x86_64",
                    })
                    self.assertTrue(
                        (not resp["ok"]) or resp["result"]["verdict"] != "shown",
                        f"mutated Stage 5 ({label}) was wrongly shown!",
                    )

            # Extract ALL eligible weighted + Gomory `r`/`s`/`q` refutation blocks from OWN `.proof`!
            def pack_own_proof_stream(proof_path):
                with open(proof_path, "r", encoding="utf-8") as f:
                    lines = f.read().splitlines()
                all_rows = bytearray()
                all_steps = bytearray()
                all_descs = bytearray()
                row_off = 0
                step_off = 0
                n_blocks = n_weighted = n_gomory = 0
                i = 0
                while i < len(lines):
                    if lines[i].startswith("r "):
                        r_rows, s_steps = [], []
                        while i < len(lines) and (lines[i].startswith("r ") or lines[i].startswith("s ")):
                            if lines[i].startswith("r "):
                                r_rows.append([int(x) for x in lines[i].split()[1:]])
                            else:
                                s_steps.append(tuple(int(x) for x in lines[i].split()[1:]))
                            i += 1
                        if i < len(lines) and lines[i] == "q":
                            nz_cols = sorted({c for row in r_rows for c in range(1, len(row)) if row[c] != 0})
                            if (
                                r_rows and len(nz_cols) <= 15 and len(s_steps) <= 256
                                and all(1 <= wa <= 64 and 1 <= wb <= 64 and 1 <= dv <= 64
                                        for _, wa, _, wb, dv in s_steps)
                            ):
                                sim = []
                                ok = True
                                for row in r_rows:
                                    vec = [row[0] if row else 0] + [row[c] if c < len(row) else 0 for c in nz_cols]
                                    vec += [0] * (16 - len(vec))
                                    if any(v < -(1 << 31) or v >= (1 << 31) for v in vec):
                                        ok = False
                                    sim.append(vec)
                                for ia, wa, ib, wb, dv in s_steps:
                                    if ia >= len(sim) or ib >= len(sim):
                                        ok = False
                                        break
                                    ra, rb = sim[ia], sim[ib]
                                    out_v = []
                                    for k in range(16):
                                        num = wa * ra[k] + wb * rb[k]
                                        if k > 0 and num % dv != 0:
                                            ok = False
                                        q = num // dv
                                        if q < -(1 << 31) or q >= (1 << 31):
                                            ok = False
                                        out_v.append(q)
                                    sim.append(out_v)
                                if (
                                    ok and sim[-1][0] < 0 and all(v == 0 for v in sim[-1][1:])
                                    and (row_off + len(sim)) * 64 <= 262144
                                    and (step_off + len(s_steps)) * 20 <= 65536
                                    and (n_blocks + 1) * 16 <= 16384
                                ):
                                    for vec in sim:
                                        all_rows.extend(struct.pack("<16I", *[(v & 0xFFFFFFFF) for v in vec]))
                                    for ia, wa, ib, wb, dv in s_steps:
                                        all_steps.extend(struct.pack("<5I", ia, wa, ib, wb, dv))
                                    all_descs.extend(struct.pack("<4I", row_off, len(r_rows), step_off, len(s_steps)))
                                    row_off += len(sim)
                                    step_off += len(s_steps)
                                    n_blocks += 1
                                    if any(wa > 1 or wb > 1 for _, wa, _, wb, _ in s_steps):
                                        n_weighted += 1
                                    if any(dv > 1 for _, _, _, _, dv in s_steps):
                                        n_gomory += 1
                    i += 1
                return bytes(all_rows), bytes(all_steps), bytes(all_descs), n_blocks, n_weighted, n_gomory

            native_tgt = "arm64" if IS_MAC_ARM64 else ("x86_64" if IS_LINUX_X86 else None)
            if native_tgt is not None:
                rb, sb, db, nb, nw, ng = pack_own_proof_stream(prfs[native_tgt])
                self.assertGreaterEqual(nb, 150, f"expected >= 150 own .proof blocks, got {nb}")
                self.assertGreaterEqual(nw, 50, f"expected >= 50 weighted own .proof blocks, got {nw}")
                self.assertGreaterEqual(ng, 50, f"expected >= 50 Gomory d>1 own .proof blocks, got {ng}")
                rows_p = os.path.join(d, "own_rows.bin")
                steps_p = os.path.join(d, "own_steps.bin")
                descs_p = os.path.join(d, "own_descs.bin")
                with open(rows_p, "wb") as f:
                    f.write(rb)
                with open(steps_p, "wb") as f:
                    f.write(sb)
                with open(descs_p, "wb") as f:
                    f.write(db)

                def stage5_c_body(fn_call):
                    return f"""
    size_t rlen = {len(rb)}, slen = {len(sb)}, dlen = {len(db)};
    uint8_t *rows = (uint8_t *)malloc(rlen);
    uint8_t *steps = (uint8_t *)malloc(slen);
    uint8_t *descs = (uint8_t *)malloc(dlen);
    CHK(rows && steps && descs);
    FILE *fr = fopen("{rows_p}", "rb"), *fs = fopen("{steps_p}", "rb"), *fd = fopen("{descs_p}", "rb");
    CHK(fr && fs && fd);
    CHK(fread(rows, 1, rlen, fr) == rlen);
    CHK(fread(steps, 1, slen, fs) == slen);
    CHK(fread(descs, 1, dlen, fd) == dlen);
    fclose(fr); fclose(fs); fclose(fd);

    /* 1. Self-verify ALL {nb} real r/s/q blocks ({nw} weighted, {ng} Gomory d>1) from OWN .proof! */
    CHK({fn_call}(rows, rlen, steps, slen, descs, dlen) == 1);

    /* 2. Tamper own stream: flip 1 byte in final derived row -> refuse (0) */
    rows[rlen - 1] ^= 1;
    CHK({fn_call}(rows, rlen, steps, slen, descs, dlen) == 0);
    rows[rlen - 1] ^= 1;

    /* 3. Tamper own stream: corrupt 1 weight wa in first step -> refuse (0) */
    uint32_t old_wa; memcpy(&old_wa, steps + 4, 4);
    uint32_t bad_wa = (old_wa == 1) ? 2 : 1;
    memcpy(steps + 4, &bad_wa, 4);
    CHK({fn_call}(rows, rlen, steps, slen, descs, dlen) == 0);
    memcpy(steps + 4, &old_wa, 4);

    /* 4. Tamper own stream: misaligned descs length -> refuse (0) */
    CHK({fn_call}(rows, rlen, steps, slen, descs, dlen - 4) == 0);

    /* 5. Synthetic 0-step trivial contradiction (ns == 0): c0 = -1, vars = 0 -> accept (1) */
    uint32_t z0[1][16]; memset(z0, 0, sizeof(z0)); z0[0][0] = (uint32_t)(-1);
    uint32_t d_z0[4] = {{ 0, 1, 0, 0 }};
    uint8_t dummy_s[20] = {{0}};
    CHK({fn_call}((const uint8_t *)z0, sizeof(z0), dummy_s, sizeof(dummy_s), (const uint8_t *)d_z0, sizeof(d_z0)) == 1);
    /* Non-contradiction c0 == 0 -> refuse (0) */
    z0[0][0] = 0;
    CHK({fn_call}((const uint8_t *)z0, sizeof(z0), dummy_s, sizeof(dummy_s), (const uint8_t *)d_z0, sizeof(d_z0)) == 0);

    /* 6. Exact Gomory floor-cut (ediv vs tdiv): (-5 + 0) / 2 = -3 (valid) vs -2 (forged tdiv!) */
    uint32_t gm[3][16]; memset(gm, 0, sizeof(gm));
    gm[0][0] = (uint32_t)(-5); gm[0][1] = 2;
    gm[1][0] = 0;              gm[1][1] = (uint32_t)(-2);
    gm[2][0] = (uint32_t)(-3); gm[2][1] = 0; /* 1*(-5)+1*0 = -5 -> ediv(-5, 2) = -3 */
    uint32_t gm_s[5] = {{ 0, 1, 1, 1, 2 }};
    uint32_t gm_d[4] = {{ 0, 2, 0, 1 }};
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 1);
    /* Forged tdiv(-5, 2) = -2 -> MUST refuse (0)! */
    gm[2][0] = (uint32_t)(-2);
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    /* Forged too-small -4 -> MUST refuse (0)! */
    gm[2][0] = (uint32_t)(-4);
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm[2][0] = (uint32_t)(-3);

    /* 7. Forged mod-2^32 wraparound attack on variable lane: 2^30*2 + 2^30*2 = 2^32 == 0 (mod 2^32) != 0 in Z! */
    uint32_t wr[3][16]; memset(wr, 0, sizeof(wr));
    wr[0][0] = (uint32_t)(-1); wr[0][1] = 0x40000000U;
    wr[1][0] = (uint32_t)(-1); wr[1][1] = 0x40000000U;
    wr[2][0] = (uint32_t)(-4); wr[2][1] = 0; /* 2*2^30 + 2*2^30 = 2^32 != 0 in exact Z! */
    uint32_t wr_s[5] = {{ 0, 2, 1, 2, 1 }};
    uint32_t wr_d[4] = {{ 0, 2, 0, 1 }};
    CHK({fn_call}((const uint8_t *)wr, sizeof(wr), (const uint8_t *)wr_s, sizeof(wr_s), (const uint8_t *)wr_d, sizeof(wr_d)) == 0);

    /* 8. Invalid divisor d=0, out-of-range d=65, forward index a_idx==cur, out-of-bounds descriptor */
    gm_s[4] = 0;
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm_s[4] = 65;
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm_s[4] = 2; gm_s[0] = 2; /* forward self-ref a_idx == cur */
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm_s[0] = 0; gm_d[0] = 1; /* (ro+ni+ns)*64 > n */
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);

    free(rows); free(steps); free(descs);
"""

                cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
                if IS_LINUX_X86 and cc:
                    sym = syms["x86_64"]
                    c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
uint64_t {sym}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
{stage5_c_body(sym)}
    puts("verifier_stage5_x86: OK");
    return 0;
}}
"""
                    c_p = os.path.join(d, "run_s5.c")
                    exe_p = os.path.join(d, "run_s5")
                    with open(c_p, "w", encoding="utf-8") as f:
                        f.write(c_src)
                    subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                    r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                    self.assertEqual(r.stdout.strip(), "verifier_stage5_x86: OK")

                elif IS_MAC_ARM64 and shutil.which("clang"):
                    with open(objs["arm64"], "rb") as f:
                        b = f.read()
                    e_shoff = struct.unpack_from("<Q", b, 40)[0]
                    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", b, 58)
                    secs = [struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize) for i in range(e_shnum)]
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
                    bin_p = os.path.join(d, "s5_arm64.bin")
                    with open(bin_p, "wb") as bf:
                        bf.write(bytes(buf))
                    c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
typedef uint64_t (*s5_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
static s5_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = (uint8_t *)malloc(n);
    FILE *fp = fopen(path, "rb");
    if (!tmp || !fp || fread(tmp, 1, n, fp) != n) exit(2);
    fclose(fp);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s5_fn_t)((uint8_t *)p + entry_off);
}}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
    s5_fn_t fn_s5 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage5_c_body("fn_s5")}
    puts("verifier_stage5_arm64: OK");
    return 0;
}}
"""
                    c_p = os.path.join(d, "run_s5_arm64.c")
                    exe_p = os.path.join(d, "run_s5_arm64")
                    with open(c_p, "w", encoding="utf-8") as f:
                        f.write(c_src)
                    subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                    r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                    self.assertEqual(r.stdout.strip(), "verifier_stage5_arm64: OK")

    def test_stage6_farkas_stream95_full_repo_and_self_check(self):
        """Stage 6 (`examples/verifier/verifier_stage6.ode`): dual-verify the 11-fn portable
        exact 95-bit signed integer (`u64 + u31` + sign), 32-column, 63-bit weight weighted
        Farkas + Euclidean Gomory floor-cut multi-block stream verifier under Lean `odeverify`
        AND standalone Rust `ode-verify2` on both x86-64 and AArch64, reject mutated verifier
        implementations, and execute the compiled native machine code on Linux x86-64 and
        Apple Silicon M6 to verify 100% of every `r`/`s`/`q` refutation block across ALL kept
        `.proof` files in the repository plus its own freshly generated `.proof` file."""
        stage6_path = os.path.join(VER, "verifier_stage6.ode")
        with tempfile.TemporaryDirectory(prefix="ode_verifier_s6_") as d:
            objs, prfs, syms, cids = {}, {}, {}, {}
            for tgt in ("x86_64", "arm64"):
                obj_p = os.path.join(d, f"s6_{tgt}.o")
                prf_p = os.path.join(d, f"s6_{tgt}.proof")
                res = ode_audit.pack_verified(
                    stage6_path, None, obj_p, prf_p,
                    fn_name="v_verify_farkas_stream95", target=tgt,
                    c_abi=True, stores=[STD_DIR], verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"stage6 ({tgt}) failed")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertEqual(res["verifiers"]["odeverify"]["output"], "shown")
                self.assertTrue(res["verifiers"]["verify2"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["output"].startswith("shown"))
                rep = ode_audit.audit_binary(
                    obj_p, prf_p, verifier="both", expect_contract=res["contract_b32"],
                )
                out = ode_audit.format_audit_report(rep)
                self.assertIn("VERIFIERS:         odeverify (shown), verify2 (shown)", out)
                self.assertIn("VERDICT:           shown", out)
                objs[tgt] = obj_p
                prfs[tgt] = prf_p
                syms[tgt] = res["symbol"]
                cids[tgt] = res["contract_b32"]

            # Identical nameless content-addressed contract across x86-64 and AArch64
            self.assertEqual(cids["x86_64"], cids["arm64"])

            # Verifier negative controls: 3 semantic mutations to Stage 6 MUST be refused
            with open(stage6_path, "r", encoding="utf-8") as sf:
                orig_s6 = sf.read()
            bad_muts = [
                ("weaken Gomory upper bound",
                 once("        if fp_lo >= nd_lo { return 0 }",
                      "        if fp_lo > nd_lo { return 0 }")),
                ("accept c0 == -0 as contradiction",
                 once("        if c0_hi == 0 { return 0 }",
                      "        if c0_hi == 1 { return 0 }")),
                ("drop non-16-byte descriptor check",
                 once("    if (dn & 15) != 0 { return 0 }",
                      "    if dn == 1 { return 0 }")),
            ]
            for label, fn_edit in bad_muts:
                with self.subTest(mutation=label):
                    mp = os.path.join(d, "bad_s6.ode")
                    with open(mp, "w", encoding="utf-8") as mf:
                        mf.write(fn_edit(orig_s6))
                    resp = ode_tool.handle_request({
                        "cmd": "check", "source": mp,
                        "fn": ["v_verify_farkas_stream95"], "target": "x86_64",
                    })
                    self.assertTrue(
                        (not resp["ok"]) or resp["result"]["verdict"] != "shown",
                        f"mutated Stage 6 ({label}) was wrongly shown!",
                    )

            def extract_rsq(paths):
                blocks = []
                for pth in paths:
                    with open(pth, "r", encoding="utf-8") as f:
                        lines = f.read().splitlines()
                    i = 0
                    while i < len(lines):
                        if lines[i].startswith("r "):
                            rows, steps = [], []
                            while i < len(lines) and (lines[i].startswith("r ") or lines[i].startswith("s ")):
                                if lines[i].startswith("r "):
                                    rows.append([int(x) for x in lines[i].split()[1:]])
                                else:
                                    steps.append(tuple(int(x) for x in lines[i].split()[1:]))
                                i += 1
                            if i < len(lines) and lines[i] == "q":
                                blocks.append((pth, rows, steps))
                        i += 1
                return blocks

            def pack_cell95(v):
                sg = 1 if v < 0 else 0
                m = -v if v < 0 else v
                return struct.pack("<QII", m & ((1 << 64) - 1), m >> 64, sg)

            def pack_stream95(blocks, require_all=False):
                all_r, all_s, all_d = bytearray(), bytearray(), bytearray()
                ro = so = cnt = skipped = 0
                for pth, r_rows, s_steps in blocks:
                    nz = sorted({c for row in r_rows for c in range(1, len(row)) if row[c] != 0})
                    ok_b = bool(r_rows) and len(nz) <= 31 and len(s_steps) <= 256
                    sim = []
                    if ok_b:
                        for row in r_rows:
                            vec = [row[0] if row else 0] + [row[c] if c < len(row) else 0 for c in nz]
                            vec += [0] * (32 - len(vec))
                            if any(abs(v) >= (1 << 95) for v in vec):
                                ok_b = False
                            sim.append(vec)
                    if ok_b:
                        for ia, wa, ib, wb, dv in s_steps:
                            if not (1 <= wa < (1 << 63) and 1 <= wb < (1 << 63) and 1 <= dv < (1 << 63)):
                                ok_b = False
                                break
                            ra, rb = sim[ia], sim[ib]
                            out_v = []
                            for k in range(32):
                                p1, p2 = wa * ra[k], wb * rb[k]
                                num = p1 + p2
                                q = num // dv
                                if (abs(p1) >= (1 << 95) or abs(p2) >= (1 << 95)
                                        or abs(q) >= (1 << 95) or abs(dv * q) >= (1 << 95)):
                                    ok_b = False
                                if k > 0 and num % dv != 0:
                                    ok_b = False
                                out_v.append(q)
                            sim.append(out_v)
                    if not ok_b or not (sim[-1][0] < 0 and all(v == 0 for v in sim[-1][1:])):
                        if require_all:
                            self.fail(f"Stage 6 could not encode repo block from {pth}")
                        skipped += 1
                        continue
                    for vec in sim:
                        for v in vec:
                            all_r.extend(pack_cell95(v))
                    for ia, wa, ib, wb, dv in s_steps:
                        all_s.extend(struct.pack("<IIQQQ", ia, ib, wa, wb, dv))
                    all_d.extend(struct.pack("<4I", ro, len(r_rows), so, len(s_steps)))
                    ro += len(sim)
                    so += len(s_steps)
                    cnt += 1
                self.assertLessEqual(len(all_r), 67108864)
                self.assertLessEqual(len(all_s), 4194304)
                self.assertLessEqual(len(all_d), 262144)
                return bytes(all_r), bytes(all_s), bytes(all_d), cnt, skipped

            native_tgt = "arm64" if IS_MAC_ARM64 else ("x86_64" if IS_LINUX_X86 else None)
            if native_tgt is not None:
                # 1. ALL kept `.proof` files across the entire Ode repository (100% coverage!)
                repo_pfs = sorted(
                    glob.glob(os.path.join(ROOT, "factory", "verified", "*.proof"))
                    + glob.glob(os.path.join(HERE, "proofs", "*.proof"))
                    + glob.glob(os.path.join(HERE, "examples", "**", "*.proof"), recursive=True)
                )
                repo_blocks = extract_rsq(repo_pfs)
                self.assertGreaterEqual(len(repo_blocks), 10000)
                rr, rs, rd, r_cnt, r_skip = pack_stream95(repo_blocks, require_all=True)
                self.assertEqual(r_skip, 0)
                self.assertEqual(r_cnt, len(repo_blocks))

                # 2. Stage 6's OWN freshly generated `.proof` file
                own_blocks = extract_rsq([prfs[native_tgt]])
                or_, os_, od_, o_cnt, _ = pack_stream95(own_blocks, require_all=False)
                self.assertGreaterEqual(o_cnt, 900, f"expected >= 900 own Stage-6 blocks, got {o_cnt}")

                repo_r_p, repo_s_p, repo_d_p = (
                    os.path.join(d, "repo_r.bin"),
                    os.path.join(d, "repo_s.bin"),
                    os.path.join(d, "repo_d.bin"),
                )
                own_r_p, own_s_p, own_d_p = (
                    os.path.join(d, "own_r.bin"),
                    os.path.join(d, "own_s.bin"),
                    os.path.join(d, "own_d.bin"),
                )
                for pth, data in (
                    (repo_r_p, rr), (repo_s_p, rs), (repo_d_p, rd),
                    (own_r_p, or_), (own_s_p, os_), (own_d_p, od_),
                ):
                    with open(pth, "wb") as f:
                        f.write(data)

                def stage6_c_body(fn_call):
                    return f"""
    /* Helper to load binary files */
    uint8_t *rr = (uint8_t *)malloc({len(rr)}), *rs = (uint8_t *)malloc({len(rs)}), *rd = (uint8_t *)malloc({len(rd)});
    uint8_t *or_ = (uint8_t *)malloc({len(or_)}), *os_ = (uint8_t *)malloc({len(os_)}), *od_ = (uint8_t *)malloc({len(od_)});
    CHK(rr && rs && rd && or_ && os_ && od_);
    FILE *f1 = fopen("{repo_r_p}", "rb"), *f2 = fopen("{repo_s_p}", "rb"), *f3 = fopen("{repo_d_p}", "rb");
    FILE *f4 = fopen("{own_r_p}", "rb"), *f5 = fopen("{own_s_p}", "rb"), *f6 = fopen("{own_d_p}", "rb");
    CHK(f1 && f2 && f3 && f4 && f5 && f6);
    CHK(fread(rr, 1, {len(rr)}, f1) == {len(rr)});
    CHK(fread(rs, 1, {len(rs)}, f2) == {len(rs)});
    CHK(fread(rd, 1, {len(rd)}, f3) == {len(rd)});
    CHK(fread(or_, 1, {len(or_)}, f4) == {len(or_)});
    CHK(fread(os_, 1, {len(os_)}, f5) == {len(os_)});
    CHK(fread(od_, 1, {len(od_)}, f6) == {len(od_)});
    fclose(f1); fclose(f2); fclose(f3); fclose(f4); fclose(f5); fclose(f6);

    /* 1. Verify 100% ({r_cnt} blocks, 0 skipped) of ALL kept repo `.proof` files in ONE native call! */
    CHK({fn_call}(rr, {len(rr)}, rs, {len(rs)}, rd, {len(rd)}) == 1);

    /* 2. Self-verify {o_cnt} real blocks from Stage 6's OWN freshly generated `.proof` file! */
    CHK({fn_call}(or_, {len(or_)}, os_, {len(os_)}, od_, {len(od_)}) == 1);

    /* 3. Tamper repo stream: flip 1 byte in final derived row -> refuse (0) */
    rr[{len(rr)} - 16] ^= 1;
    CHK({fn_call}(rr, {len(rr)}, rs, {len(rs)}, rd, {len(rd)}) == 0);
    rr[{len(rr)} - 16] ^= 1;

    /* 4. Tamper own stream: corrupt 1 weight wa -> refuse (0), misaligned descs -> refuse (0) */
    uint64_t old_wa; memcpy(&old_wa, os_ + 8, 8);
    uint64_t bad_wa = (old_wa == 1) ? 2 : 1;
    memcpy(os_ + 8, &bad_wa, 8);
    CHK({fn_call}(or_, {len(or_)}, os_, {len(os_)}, od_, {len(od_)}) == 0);
    memcpy(os_ + 8, &old_wa, 8);
    CHK({fn_call}(or_, {len(or_)}, os_, {len(os_)}, od_, {len(od_)} - 4) == 0);

    typedef struct {{ uint64_t lo; uint32_t hi; uint32_t sg; }} Cell95;
    typedef struct {{ uint32_t ia; uint32_t ib; uint64_t wa; uint64_t wb; uint64_t d; }} Step95;

    /* 5. Zero-step trivial contradiction: -1 accepted; +0 and -0 refused */
    Cell95 z0[1][32]; memset(z0, 0, sizeof(z0));
    z0[0][0].lo = 1; z0[0][0].hi = 0; z0[0][0].sg = 1;
    Step95 dummy_s = {{0, 0, 1, 1, 1}};
    uint32_t d_z0[4] = {{0, 1, 0, 0}};
    CHK({fn_call}((const uint8_t *)z0, sizeof(z0), (const uint8_t *)&dummy_s, sizeof(dummy_s), (const uint8_t *)d_z0, sizeof(d_z0)) == 1);
    z0[0][0].lo = 0; /* -0 is NOT strictly negative! */
    CHK({fn_call}((const uint8_t *)z0, sizeof(z0), (const uint8_t *)&dummy_s, sizeof(dummy_s), (const uint8_t *)d_z0, sizeof(d_z0)) == 0);
    z0[0][0].sg = 0; /* +0 */
    CHK({fn_call}((const uint8_t *)z0, sizeof(z0), (const uint8_t *)&dummy_s, sizeof(dummy_s), (const uint8_t *)d_z0, sizeof(d_z0)) == 0);

    /* 6. Exact Euclidean Gomory floor-cut (`ediv` vs `tdiv`): (-7) // 3 = -3 valid vs -2 (forged tdiv) */
    Cell95 gm[3][32]; memset(gm, 0, sizeof(gm));
    gm[0][0] = (Cell95){{7, 0, 1}}; gm[0][1] = (Cell95){{3, 0, 0}};
    gm[1][0] = (Cell95){{0, 0, 0}}; gm[1][1] = (Cell95){{3, 0, 1}};
    gm[2][0] = (Cell95){{3, 0, 1}}; gm[2][1] = (Cell95){{0, 0, 0}};
    Step95 gm_s = {{0, 1, 1, 1, 3}};
    uint32_t gm_d[4] = {{0, 2, 0, 1}};
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 1);
    gm[2][0].lo = 2; /* forged tdiv(-7, 3) = -2 -> refuse */
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm[2][0].lo = 4; /* forged -4 -> refuse */
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm[2][0].lo = 3;

    /* 7. Exact 94-bit intermediate (`2^62 * 2^32 = 2^94 < 2^95`) accepted; 95-bit overflow (`2^62 * 2^33 = 2^95`) refused! */
    Cell95 big[3][32]; memset(big, 0, sizeof(big));
    big[0][0] = (Cell95){{1, 0, 1}}; big[0][31] = (Cell95){{1ULL << 32, 0, 0}};
    big[1][0] = (Cell95){{0, 0, 0}}; big[1][31] = (Cell95){{1ULL << 32, 0, 1}};
    big[2][0] = (Cell95){{1ULL << 62, 0, 1}}; big[2][31] = (Cell95){{0, 0, 0}};
    Step95 big_s = {{0, 1, 1ULL << 62, 1ULL << 62, 1}};
    uint32_t big_d[4] = {{0, 2, 0, 1}};
    CHK({fn_call}((const uint8_t *)big, sizeof(big), (const uint8_t *)&big_s, sizeof(big_s), (const uint8_t *)big_d, sizeof(big_d)) == 1);
    /* Double lane 31 to `2^33` -> `2^62 * 2^33 = 2^95` hits 95-bit overflow guard -> MUST refuse (0)! */
    big[0][31].lo = 1ULL << 33; big[1][31].lo = 1ULL << 33;
    CHK({fn_call}((const uint8_t *)big, sizeof(big), (const uint8_t *)&big_s, sizeof(big_s), (const uint8_t *)big_d, sizeof(big_d)) == 0);

    /* 8. Invalid encodings: sg == 2, hi == 2^31, d == 0, wa == 2^63, forward a_idx == cur */
    gm[0][1].sg = 2;
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm[0][1].sg = 0; gm[0][1].hi = 1U << 31;
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm[0][1].hi = 0; gm_s.d = 0;
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm_s.d = 3; gm_s.wa = 1ULL << 63;
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);
    gm_s.wa = 1; gm_s.ia = 2;
    CHK({fn_call}((const uint8_t *)gm, sizeof(gm), (const uint8_t *)&gm_s, sizeof(gm_s), (const uint8_t *)gm_d, sizeof(gm_d)) == 0);

    free(rr); free(rs); free(rd); free(or_); free(os_); free(od_);
"""

                cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
                if IS_LINUX_X86 and cc:
                    sym = syms["x86_64"]
                    c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
uint64_t {sym}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
{stage6_c_body(sym)}
    puts("verifier_stage6_x86: OK");
    return 0;
}}
"""
                    c_p = os.path.join(d, "run_s6.c")
                    exe_p = os.path.join(d, "run_s6")
                    with open(c_p, "w", encoding="utf-8") as f:
                        f.write(c_src)
                    subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                    r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                    self.assertEqual(r.stdout.strip(), "verifier_stage6_x86: OK")

                elif IS_MAC_ARM64 and shutil.which("clang"):
                    with open(objs["arm64"], "rb") as f:
                        b = f.read()
                    e_shoff = struct.unpack_from("<Q", b, 40)[0]
                    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", b, 58)
                    secs = [struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize) for i in range(e_shnum)]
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
                    bin_p = os.path.join(d, "s6_arm64.bin")
                    with open(bin_p, "wb") as bf:
                        bf.write(bytes(buf))
                    c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
typedef uint64_t (*s6_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
static s6_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = (uint8_t *)malloc(n);
    FILE *fp = fopen(path, "rb");
    if (!tmp || !fp || fread(tmp, 1, n, fp) != n) exit(2);
    fclose(fp);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s6_fn_t)((uint8_t *)p + entry_off);
}}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
    s6_fn_t fn_s6 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage6_c_body("fn_s6")}
    puts("verifier_stage6_arm64: OK");
    return 0;
}}
"""
                    c_p = os.path.join(d, "run_s6_arm64.c")
                    exe_p = os.path.join(d, "run_s6_arm64")
                    with open(c_p, "w", encoding="utf-8") as f:
                        f.write(c_src)
                    subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                    r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                    self.assertEqual(r.stdout.strip(), "verifier_stage6_arm64: OK")

    def test_stage7_raw_ascii_rsq_full_repo_and_self_check(self):
        """Stage 7 (`examples/verifier/verifier_stage7.ode`, importing Stage 6 via content-addressed
        `use s6 = ...`): dual-verify the 20-fn end-to-end raw ASCII `.proof` `r`/`s`/`q` parser +
        exact 95-bit weighted Farkas & Gomory verifier on both x86-64 and AArch64 (`--verifier both`),
        reject mutated verifier sources, and execute compiled native machine code on Linux x86-64 and
        Apple Silicon M6 directly on raw ASCII `.proof` bytes from ALL kept repo `.proof` files
        (100% coverage, including 808-column AVX-512 BLAKE3 blocks) plus Stage 7's own `.proof`."""
        stage7_path = os.path.join(VER, "verifier_stage7.ode")
        with tempfile.TemporaryDirectory(prefix="ode_verifier_s7_") as d:
            objs, prfs, syms, cids = {}, {}, {}, {}
            for tgt in ("x86_64", "arm64"):
                obj_p = os.path.join(d, f"s7_{tgt}.o")
                prf_p = os.path.join(d, f"s7_{tgt}.proof")
                res = ode_audit.pack_verified(
                    stage7_path, None, obj_p, prf_p,
                    fn_name="v_verify_ascii_rsq_block95", target=tgt,
                    c_abi=True, stores=[STD_DIR], verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"stage7 ({tgt}) failed")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertEqual(res["verifiers"]["odeverify"]["output"], "shown")
                self.assertTrue(res["verifiers"]["verify2"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["output"].startswith("shown"))
                rep = ode_audit.audit_binary(
                    obj_p, prf_p, verifier="both", expect_contract=res["contract_b32"],
                )
                out = ode_audit.format_audit_report(rep)
                self.assertIn("VERIFIERS:         odeverify (shown), verify2 (shown)", out)
                self.assertIn("VERDICT:           shown", out)
                objs[tgt] = obj_p
                prfs[tgt] = prf_p
                syms[tgt] = res["symbol"]
                cids[tgt] = res["contract_b32"]

            # Identical nameless content-addressed contract across x86-64 and AArch64
            self.assertEqual(cids["x86_64"], cids["arm64"])

            # Verifier negative controls: 3 semantic mutations to Stage 7 MUST be refused
            with open(stage7_path, "r", encoding="utf-8") as sf:
                orig_s7 = sf.read()
            bad_muts = [
                ("skip zero check on omitted raw columns",
                 once("            if txt[p + 1] != 48 { return 65537 }",
                      "            if txt[p + 1] == 0 { return 65537 }")),
                ("allow duplicate column indices in cmap",
                 once("        if cur <= prev { return 0 }",
                      "        if cur < prev { return 0 }")),
                ("allow trailing bytes after q\\n",
                 once("    if p_end + 2 != tn { return 0 }",
                      "    if p_end > tn { return 0 }")),
            ]
            for label, fn_edit in bad_muts:
                with self.subTest(mutation=label):
                    mp = os.path.join(d, "bad_s7.ode")
                    with open(mp, "w", encoding="utf-8") as mf:
                        mf.write(fn_edit(orig_s7))
                    resp = ode_tool.handle_request({
                        "cmd": "check", "source": mp,
                        "fn": ["v_verify_ascii_rsq_block95"], "target": "x86_64",
                        "stores": [VER, STD_DIR],
                    })
                    self.assertTrue(
                        (not resp["ok"]) or resp["result"]["verdict"] != "shown",
                        f"mutated Stage 7 ({label}) was wrongly shown!",
                    )

            def extract_raw_rsq(paths):
                blocks = []
                for pth in paths:
                    with open(pth, "r", encoding="utf-8") as f:
                        lines = f.read().splitlines()
                    i = 0
                    while i < len(lines):
                        if lines[i].startswith("r "):
                            start = i
                            rows, steps = [], []
                            while i < len(lines) and (lines[i].startswith("r ") or lines[i].startswith("s ")):
                                if lines[i].startswith("r "):
                                    rows.append([int(x) for x in lines[i].split()[1:]])
                                else:
                                    steps.append(tuple(int(x) for x in lines[i].split()[1:]))
                                i += 1
                            if i < len(lines) and lines[i] == "q":
                                raw_ascii = ("\n".join(lines[start:i + 1]) + "\n").encode("ascii")
                                blocks.append((pth, raw_ascii, rows, steps))
                        i += 1
                return blocks

            def pack_cell95(v):
                sg = 1 if v < 0 else 0
                m = -v if v < 0 else v
                return struct.pack("<QII", m & ((1 << 64) - 1), m >> 64, sg)

            def pack_ascii_blob(blocks, require_all=False):
                out_b = bytearray()
                cnt = skipped = 0
                for pth, raw_ascii, r_rows, s_steps in blocks:
                    nz = sorted({c for row in r_rows for c in range(1, len(row)) if row[c] != 0})
                    ok_b = bool(r_rows) and len(nz) <= 31 and len(s_steps) <= 256 and len(raw_ascii) <= 65536
                    sim = []
                    if ok_b:
                        for row in r_rows:
                            vec = [row[0] if row else 0] + [row[c] if c < len(row) else 0 for c in nz]
                            vec += [0] * (32 - len(vec))
                            if any(abs(v) >= (1 << 95) for v in vec):
                                ok_b = False
                            sim.append(vec)
                    if ok_b:
                        for ia, wa, ib, wb, dv in s_steps:
                            if not (1 <= wa < (1 << 63) and 1 <= wb < (1 << 63) and 1 <= dv < (1 << 63)):
                                ok_b = False
                                break
                            ra, rb = sim[ia], sim[ib]
                            out_v = []
                            for k in range(32):
                                p1, p2 = wa * ra[k], wb * rb[k]
                                num = p1 + p2
                                q = num // dv
                                if (abs(p1) >= (1 << 95) or abs(p2) >= (1 << 95)
                                        or abs(q) >= (1 << 95) or abs(dv * q) >= (1 << 95)):
                                    ok_b = False
                                if k > 0 and num % dv != 0:
                                    ok_b = False
                                out_v.append(q)
                            sim.append(out_v)
                    if not ok_b or not (sim[-1][0] < 0 and all(v == 0 for v in sim[-1][1:])):
                        if require_all:
                            self.fail(f"Stage 7 could not encode repo block from {pth}")
                        skipped += 1
                        continue
                    rows_b = bytearray()
                    for vec in sim:
                        for v in vec:
                            rows_b.extend(pack_cell95(v))
                    meta_b = bytearray(struct.pack("<4I", len(nz), len(r_rows), len(s_steps), 0))
                    cmap_pad = nz + [0] * (32 - len(nz))
                    meta_b.extend(struct.pack("<32I", *cmap_pad))
                    for ia, wa, ib, wb, dv in s_steps:
                        meta_b.extend(struct.pack("<IIQQQ", ia, ib, wa, wb, dv))
                    out_b.extend(struct.pack("<3I", len(raw_ascii), len(rows_b), len(meta_b)))
                    out_b.extend(raw_ascii)
                    out_b.extend(rows_b)
                    out_b.extend(meta_b)
                    cnt += 1
                return bytes(out_b), cnt, skipped

            native_tgt = "arm64" if IS_MAC_ARM64 else ("x86_64" if IS_LINUX_X86 else None)
            if native_tgt is not None:
                repo_pfs = sorted(
                    glob.glob(os.path.join(ROOT, "factory", "verified", "*.proof"))
                    + glob.glob(os.path.join(HERE, "proofs", "*.proof"))
                    + glob.glob(os.path.join(HERE, "examples", "**", "*.proof"), recursive=True)
                )
                repo_blocks = extract_raw_rsq(repo_pfs)
                self.assertGreaterEqual(len(repo_blocks), 10000)
                repo_blob, r_cnt, r_skip = pack_ascii_blob(repo_blocks, require_all=True)
                self.assertEqual(r_skip, 0)
                self.assertEqual(r_cnt, len(repo_blocks))

                own_blocks = extract_raw_rsq([prfs[native_tgt]])
                own_blob, o_cnt, _ = pack_ascii_blob(own_blocks, require_all=False)
                self.assertGreaterEqual(o_cnt, 1400, f"expected >= 1400 own Stage-7 blocks, got {o_cnt}")

                repo_blob_p = os.path.join(d, "s7_repo.bin")
                own_blob_p = os.path.join(d, "s7_own.bin")
                with open(repo_blob_p, "wb") as f:
                    f.write(repo_blob)
                with open(own_blob_p, "wb") as f:
                    f.write(own_blob)

                def stage7_c_body(fn_call):
                    return f"""
    typedef struct {{ uint64_t lo; uint32_t hi; uint32_t sg; }} Cell95;
    typedef struct {{ uint32_t ia; uint32_t ib; uint64_t wa; uint64_t wb; uint64_t d; }} Step95;
    const char *blobs[2] = {{ "{repo_blob_p}", "{own_blob_p}" }};
    size_t expect_cnt[2] = {{ {r_cnt}, {o_cnt} }};
    for (int bi = 0; bi < 2; bi++) {{
        FILE *fp = fopen(blobs[bi], "rb"); CHK(fp != NULL);
        fseek(fp, 0, SEEK_END); size_t sz = (size_t)ftell(fp); fseek(fp, 0, SEEK_SET);
        uint8_t *buf = (uint8_t *)malloc(sz ? sz : 1); CHK(buf != NULL);
        if (sz) CHK(fread(buf, 1, sz, fp) == sz);
        fclose(fp);
        size_t off = 0, cnt = 0;
        while (off < sz) {{
            uint32_t hdr[3]; memcpy(hdr, buf + off, 12); off += 12;
            uint8_t *txt = buf + off; off += hdr[0];
            uint8_t *rows = buf + off; off += hdr[1];
            uint8_t *meta = buf + off; off += hdr[2];
            CHK({fn_call}(txt, hdr[0], rows, hdr[1], meta, hdr[2]) == 1);
            if (cnt == 0) {{
                /* Tamper 1 ASCII byte in first block -> refuse (0) */
                uint8_t saved_ch = txt[0]; txt[0] = 'x';
                CHK({fn_call}(txt, hdr[0], rows, hdr[1], meta, hdr[2]) == 0);
                txt[0] = saved_ch;
                /* Tamper 1 binary byte in rows -> refuse (0) */
                rows[0] ^= 1;
                CHK({fn_call}(txt, hdr[0], rows, hdr[1], meta, hdr[2]) == 0);
                rows[0] ^= 1;
            }}
            cnt++;
        }}
        CHK(cnt == expect_cnt[bi]);
        free(buf);
    }}

    /* Adversarial ASCII parser & sparse projection attacks (ALL MUST REFUSE 0!) */
    uint8_t meta_a[144 + 32]; memset(meta_a, 0, sizeof(meta_a));
    Cell95 rows_a[3][32]; memset(rows_a, 0, sizeof(rows_a));
    uint32_t hdr_a[4] = {{0, 1, 0, 0}}; memcpy(meta_a, hdr_a, 16);
    rows_a[0][0] = (Cell95){{1, 0, 1}};

    /* A. Valid minimal 0-step raw ASCII contradiction */
    const char *ok0 = "r -1\\nq\\n";
    CHK({fn_call}((const uint8_t *)ok0, strlen(ok0), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 1);

    /* B. Hidden non-zero variable column omitted from cmap -> refuse (0) */
    const char *smuggle = "r -1 1\\nq\\n";
    CHK({fn_call}((const uint8_t *)smuggle, strlen(smuggle), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);

    /* C. Multi-digit leading-zero omitted column ("01") -> refuse (0) */
    const char *lead0 = "r -1 01\\nq\\n";
    CHK({fn_call}((const uint8_t *)lead0, strlen(lead0), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);

    /* D. Trailing bytes after q\\n -> refuse (0) */
    const char *trail = "r -1\\nq\\nX";
    CHK({fn_call}((const uint8_t *)trail, strlen(trail), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);

    /* E. Trailing space before newline -> refuse (0) */
    const char *tspace = "r -1 \\nq\\n";
    CHK({fn_call}((const uint8_t *)tspace, strlen(tspace), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);

    /* F. Negative zero "-0" -> refuse (0) */
    rows_a[0][0] = (Cell95){{0, 0, 1}};
    const char *neg0 = "r -0\\nq\\n";
    CHK({fn_call}((const uint8_t *)neg0, strlen(neg0), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);
    rows_a[0][0] = (Cell95){{1, 0, 1}};

    /* G. Unused dense lane non-zero smuggling when r line ended early -> refuse (0) */
    rows_a[0][1] = (Cell95){{1, 0, 0}};
    CHK({fn_call}((const uint8_t *)ok0, strlen(ok0), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);
    rows_a[0][1] = (Cell95){{0, 0, 0}};

    /* H. Non-increasing / duplicate / zero cmap entries -> refuse (0) */
    uint32_t hdr_c2[4] = {{2, 1, 0, 0}}; memcpy(meta_a, hdr_c2, 16);
    uint32_t bad_cm[2] = {{2, 2}}; memcpy(meta_a + 16, bad_cm, 8);
    const char *c2_ok = "r -1 0 0\\nq\\n";
    CHK({fn_call}((const uint8_t *)c2_ok, strlen(c2_ok), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);
    uint32_t bad_cm0[2] = {{0, 1}}; memcpy(meta_a + 16, bad_cm0, 8);
    CHK({fn_call}((const uint8_t *)c2_ok, strlen(c2_ok), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);

    /* I. Exact 95-bit decimal boundary: -2^94 (-19807040628566084398385987584) accepted, -2^95 refused! */
    memset(meta_a, 0, sizeof(meta_a));
    memcpy(meta_a, hdr_a, 16);
    memset(rows_a, 0, sizeof(rows_a));
    rows_a[0][0] = (Cell95){{0, 1U << 30, 1}}; /* -2^94 */
    const char *ok94 = "r -19807040628566084398385987584\\nq\\n";
    CHK({fn_call}((const uint8_t *)ok94, strlen(ok94), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 1);
    const char *ov95 = "r -39614081257132168796771975168\\nq\\n";
    CHK({fn_call}((const uint8_t *)ov95, strlen(ov95), (const uint8_t *)rows_a, sizeof(rows_a), meta_a, 144) == 0);
"""

                cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
                if IS_LINUX_X86 and cc:
                    sym = syms["x86_64"]
                    c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
uint64_t {sym}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
{stage7_c_body(sym)}
    puts("verifier_stage7_x86: OK");
    return 0;
}}
"""
                    c_p = os.path.join(d, "run_s7.c")
                    exe_p = os.path.join(d, "run_s7")
                    with open(c_p, "w", encoding="utf-8") as f:
                        f.write(c_src)
                    subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                    r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                    self.assertEqual(r.stdout.strip(), "verifier_stage7_x86: OK")

                elif IS_MAC_ARM64 and shutil.which("clang"):
                    with open(objs["arm64"], "rb") as f:
                        b = f.read()
                    e_shoff = struct.unpack_from("<Q", b, 40)[0]
                    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", b, 58)
                    secs = [struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize) for i in range(e_shnum)]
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
                    bin_p = os.path.join(d, "s7_arm64.bin")
                    with open(bin_p, "wb") as bf:
                        bf.write(bytes(buf))
                    c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
typedef uint64_t (*s7_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
static s7_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = (uint8_t *)malloc(n);
    FILE *fp = fopen(path, "rb");
    if (!tmp || !fp || fread(tmp, 1, n, fp) != n) exit(2);
    fclose(fp);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s7_fn_t)((uint8_t *)p + entry_off);
}}
#define CHK(cond) do {{ if (!(cond)) {{ fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; }} }} while (0)
int main(void) {{
    s7_fn_t fn_s7 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage7_c_body("fn_s7")}
    puts("verifier_stage7_arm64: OK");
    return 0;
}}
"""
                    c_p = os.path.join(d, "run_s7_arm64.c")
                    exe_p = os.path.join(d, "run_s7_arm64")
                    with open(c_p, "w", encoding="utf-8") as f:
                        f.write(c_src)
                    subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                    r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                    self.assertEqual(r.stdout.strip(), "verifier_stage7_arm64: OK")

    def test_stage8_sym_exec_verifier_dual_and_native(self):
        """Stage 8 (`examples/verifier/verifier_stage8.ode`): dual-verify the 42-fn portable
        end-to-end linear symbolic-execution verifier (importing Stage 6 by content-addressed
        BLAKE3-256 digest) under Lean `odeverify` AND Rust `ode-verify2` on both x86-64 and
        AArch64, reject 3 mutated verifier controls, decode REAL compiled x86-64 and AArch64
        ELF `.o` programs via `estimate.decode_object`, execute compiled native Stage-8
        machine code on both real programs (8/8 accept) and 12 adversarial attacks (12/12 refuse)."""
        import prove
        import klin
        if os.path.join(ROOT, "advice") not in sys.path:
            sys.path.insert(0, os.path.join(ROOT, "advice"))
        import estimate
        import ode_unified

        if not os.path.isfile(prove.EXE):
            self.skipTest("requires built proof-core odeverify")
        verifier = "both" if os.path.isfile(os.path.join(HERE, "verify2-rs", "target", "release", "ode-verify2")) else "odeverify"
        src_path = os.path.join(HERE, "examples", "verifier", "verifier_stage8.ode")
        with open(src_path, "r", encoding="utf-8") as f:
            s8_src = f.read()

        with tempfile.TemporaryDirectory(prefix="ode_verifier_s8_") as d:
            objs, syms, cids = {}, {}, {}
            for arch in ("x86_64", "arm64"):
                obj_p = os.path.join(d, f"s8_{arch}.o")
                prf_p = os.path.join(d, f"s8_{arch}.proof")
                res = ode_audit.pack_verified(
                    src_path, None, obj_p, prf_p,
                    fn_name="v_verify_sym_prog95", target=arch, c_abi=True,
                    verifier=verifier, stores=(STD_DIR,),
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                objs[arch], syms[arch], cids[arch] = obj_p, res["symbol"], res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])
            self.assertEqual(cids["x86_64"], "znnacyakyhcpghtznru7gal5sc6c2g4lid5p6vhoeuyrxm3tynia")

            # 3 mutated Stage-8 verifier negative controls (each MUST be refused)
            muts = [
                ("drop_dag_check", "v_check_jmp95",
                 "    if states.u32(s_sh2) != tgt { return 0 }",
                 "    if states.u32(s_sh2) == 9999 { return 0 }"),
                ("drop_frame_check", "v_check_mov95",
                 "    let fok: u64 := v_regs_frame95(states, sn, reg_base, s_rb, dst)\n    if fok == 0 { return 0 }",
                 "    let fok: u64 := v_regs_frame95(states, sn, reg_base, s_rb, dst)\n    if fok == 99 { return 0 }"),
                ("drop_cmp_flag_check", "v_check_cmp95",
                 "    if fa_ok == 0 { return 0 }",
                 "    if fa_ok == 99 { return 0 }"),
            ]
            for tag, mfn, old_s, new_s in muts:
                self.assertIn(old_s, s8_src, f"missing anchor for {tag}")
                mp = os.path.join(d, f"s8_bad_{tag}.ode")
                msrc = s8_src.replace(old_s, new_s, 1)
                # Exported C-ABI test entry needs an explicit `stack` budget
                msrc = msrc.replace(
                    f"fn {mfn}(",
                    f"// mut {tag}\nfn {mfn}(",
                    1,
                )
                msrc = msrc.replace(
                    "    trace depends on prog, pn, states, sn, si\n{\n",
                    "    trace depends on prog, pn, states, sn, si\n    stack 512\n{\n",
                )
                with open(mp, "w", encoding="utf-8") as mf:
                    mf.write(msrc)
                with self.assertRaises(ode_audit.PackProofError, msg=f"{tag} must be refused"):
                    ode_audit.pack_verified(
                        mp, None, os.path.join(d, f"b_{tag}.o"), os.path.join(d, f"b_{tag}.proof"),
                        fn_name=mfn, target="x86_64", c_abi=True,
                        verifier="odeverify", stores=(STD_DIR, VER),
                    )

            # ---- Helpers: Cell95 encoding, Farkas cert builder, real ELF->Stage-8 decoder ----
            MASK64 = (1 << 64) - 1
            DEAD = 0xFFFFFFFF

            def enc_row95(vec):
                out = bytearray(512)
                for k, v in enumerate(vec[:32]):
                    sg = 1 if v < 0 else 0
                    mag = -v if v < 0 else v
                    assert mag < (1 << 95), f"Cell95 overflow: {v}"
                    struct.pack_into("<QII", out, k * 16, mag & MASK64, mag >> 64, sg)
                return bytes(out)

            def r_const(c):
                r = [0] * 32
                r[0] = c
                return r

            def r_var(i):
                r = [0] * 32
                r[i] = 1
                return r

            def r_add(a, b):
                return [a[i] + b[i] for i in range(32)]

            def r_sub(a, b):
                return [a[i] - b[i] for i in range(32)]

            def r_neg(a):
                return [-x for x in a]

            def r_scale(a, k):
                return [x * k for x in a]

            def to_klin(vec):
                c = tuple(sorted((f"v{i - 1:05d}", v) for i, v in enumerate(vec) if i > 0 and v != 0))
                return klin.Lin(c, vec[0])

            def build_farkas_cert(facts, goal_row):
                """Build a Stage-8/Stage-6 certificate refuting `facts + [goal_row]` via `prove.refutation`."""
                # Handle immediate 0-step contradiction (`goal_row` itself has c0 < 0 and all vars 0)
                if goal_row[0] < 0 and all(x == 0 for x in goal_row[1:32]):
                    buf = bytearray()
                    buf += struct.pack("<IIII", 1, 0, 0, 0)
                    buf += bytes(16)
                    buf += enc_row95(goal_row)
                    return bytes(buf)
                sys_raw = [list(f[:32]) for f in facts] + [list(goal_row[:32])]
                sys_lin = [klin.Facts.norm(to_klin(v)) for v in sys_raw]
                # Map each normalized row back to its original index in `sys_raw` (preferring goal index last)
                pf = prove.refutation(sys_lin, seed=-1)
                assert pf is not None, f"prove.refutation failed for goal={goal_row[:6]} under {len(facts)} facts"
                lines = prove.proof_text(pf, sys_lin)
                assert lines[0].startswith("p "), f"unexpected proof_text: {lines}"
                p_idxs = [int(x) for x in lines[0].split()[1:]]
                raw_steps = []
                for ln in lines[1:]:
                    toks = ln.split()
                    if toks[0] == "s":
                        raw_steps.append((int(toks[1]), int(toks[2]), int(toks[3]), int(toks[4]), int(toks[5])))
                goal_sys_idx = len(facts)
                # Ensure `goal_sys_idx` is the LAST init row (index `n_init - 1`)
                if goal_sys_idx not in p_idxs:
                    p_idxs.append(goal_sys_idx)
                pos_goal = p_idxs.index(goal_sys_idx)
                perm = {}
                new_p = []
                for old_i, si_idx in enumerate(p_idxs):
                    if old_i == pos_goal:
                        continue
                    perm[old_i] = len(new_p)
                    new_p.append(si_idx)
                perm[pos_goal] = len(new_p)
                new_p.append(goal_sys_idx)
                n_init = len(new_p)
                n_init_old = len(p_idxs)
                all_rows = [list(sys_raw[si_idx]) for si_idx in new_p]
                used_hints = [si_idx for si_idx in new_p[:-1]] + [0]
                steps = []
                # If any starting row had variable GCD > 1 (normalized by `klin.Facts.norm`),
                # emit one exact Gomory floor-cut step `(i, 1, i, 1, 2*g)` to produce its
                # normalized row in Stage 6!
                from math import gcd as _gcd
                norm_idx = {}
                for i in range(n_init):
                    rv = all_rows[i]
                    g = 0
                    for k in range(1, 32):
                        g = _gcd(g, abs(rv[k]))
                    if g > 1:
                        norm_idx[i] = len(all_rows)
                        nr = [rv[0] // g] + [rv[k] // g for k in range(1, 32)]
                        all_rows.append(nr)
                        steps.append((i, 1, i, 1, 2 * g))
                    else:
                        norm_idx[i] = i
                step_base = len(all_rows)
                for ia, wa, ib, wb, dv in raw_steps:
                    ni_a = norm_idx[perm[ia]] if ia < n_init_old else (step_base + (ia - n_init_old))
                    ni_b = norm_idx[perm[ib]] if ib < n_init_old else (step_base + (ib - n_init_old))
                    ra, rb = all_rows[ni_a], all_rows[ni_b]
                    comb = [wa * ra[k] + wb * rb[k] for k in range(32)]
                    if dv > 1:
                        comb[0] = comb[0] // dv
                        for k in range(1, 32):
                            assert comb[k] % dv == 0
                            comb[k] = comb[k] // dv
                    all_rows.append(comb)
                    steps.append((ni_a, wa, ni_b, wb, dv))
                assert all_rows[-1][0] < 0 and all(x == 0 for x in all_rows[-1][1:]), (
                    f"not contradiction: {all_rows[-1][:6]}"
                )
                pad_hints = ((n_init * 4 + 15) // 16) * 16
                buf = bytearray()
                buf += struct.pack("<IIII", n_init, len(steps), 0, 0)
                hb = bytearray(pad_hints)
                for i, h in enumerate(used_hints):
                    struct.pack_into("<I", hb, i * 4, h)
                buf += hb
                for r in all_rows:
                    buf += enc_row95(r)
                for (ia, wa, ib, wb, dv) in steps:
                    buf += struct.pack("<IIQQQ", ia, ib, wa, wb, dv)
                return bytes(buf)

            def decode_real_elf_to_stage8(ode_src, fn_name, arch):
                """Compile real High-Level Ode source to native ELF `.o` on `arch`, decode the
                actual machine bytes via `estimate.decode_object`, and translate the canonical
                decoded instructions into Stage 8's 12-opcode format."""
                sp = os.path.join(d, f"tgt_{fn_name}_{arch}.ode")
                with open(sp, "w", encoding="utf-8") as f:
                    f.write(ode_src)
                parsed = ode_unified.parse_unified(ode_src, sp, c_abi_fn=fn_name, stores=(STD_DIR,))
                _, compiled = ode_tool.compile_source(sp, target=arch, parsed=parsed)
                rec = next(c for c in compiled if c["symbol"] == fn_name)
                op = os.path.join(d, f"tgt_{fn_name}_{arch}.o")
                with open(op, "wb") as f:
                    f.write(rec["elf"])
                _, dec = estimate.decode_object(op, fn_name, arch)
                if arch == "arm64":
                    reg_map = {".x0": 0, ".x1": 1, ".x2": 2, ".x3": 3,
                               ".x8": 4, ".x9": 5, ".x10": 6, ".x11": 7}
                else:
                    reg_map = {".rdi": 0, ".rsi": 1, ".rdx": 2, ".rcx": 3,
                               ".r8": 4, ".r9": 5, ".rax": 6, ".r10": 7}
                cond_map = {
                    ".jb": 0, ".blo": 0, ".jae": 1, ".bhs": 1,
                    ".jbe": 2, ".bls": 2, ".ja": 3, ".bhi": 3,
                    ".je": 4, ".beq": 4,
                }
                addr_to_pc = {}
                raw_ir = []
                for pc_addr, _next_pc, sexp in dec:
                    addr_to_pc[pc_addr] = len(raw_ir)
                    s = sexp.strip()
                    if s == ".ret":
                        if arch == "x86_64":
                            raw_ir.append(("MOV_RR", 0, reg_map[".rax"], 0))
                        raw_ir.append(("RET", 0, 0, 0))
                        continue
                    toks = re.findall(r"\.[a-z0-9_]+|0x[0-9a-fA-F]+|\d+", s)
                    mn = toks[0]
                    if mn in cond_map:
                        raw_ir.append(("JCC", cond_map[mn], 0, int(toks[1], 0)))
                    elif mn in (".jmp", ".b"):
                        raw_ir.append(("JMP", 0, 0, int(toks[1], 0)))
                    elif arch == "arm64":
                        if mn == ".mov":
                            raw_ir.append(("MOV_RR", reg_map[toks[1]], reg_map[toks[2]], 0))
                        elif mn == ".movi":
                            raw_ir.append(("MOV_RI", reg_map[toks[1]], 0, int(toks[2], 0)))
                        elif mn == ".add":
                            dst, s1, s2 = reg_map[toks[1]], reg_map[toks[2]], reg_map[toks[3]]
                            if dst != s1:
                                raw_ir.append(("MOV_RR", dst, s1, 0))
                            raw_ir.append(("ADD_RR", dst, s2, 0))
                        elif mn == ".addi":
                            dst, s1, im = reg_map[toks[1]], reg_map[toks[2]], int(toks[3], 0)
                            if dst != s1:
                                raw_ir.append(("MOV_RR", dst, s1, 0))
                            raw_ir.append(("ADD_RI", dst, 0, im))
                        elif mn == ".sub":
                            dst, s1, s2 = reg_map[toks[1]], reg_map[toks[2]], reg_map[toks[3]]
                            if dst != s1:
                                raw_ir.append(("MOV_RR", dst, s1, 0))
                            raw_ir.append(("SUB_RR", dst, s2, 0))
                        elif mn == ".subi":
                            dst, s1, im = reg_map[toks[1]], reg_map[toks[2]], int(toks[3], 0)
                            if dst != s1:
                                raw_ir.append(("MOV_RR", dst, s1, 0))
                            raw_ir.append(("SUB_RI", dst, 0, im))
                        elif mn == ".cmp":
                            raw_ir.append(("CMP_RR", reg_map[toks[1]], reg_map[toks[2]], 0))
                        elif mn == ".cmpi":
                            raw_ir.append(("CMP_RI", reg_map[toks[1]], 0, int(toks[2], 0)))
                        else:
                            raise AssertionError(f"unexpected arm64 insn: {s}")
                    else:
                        # x86_64: `.op 64 (.reg .dst) (.reg .src | .imm 0xN)`
                        dst = reg_map[toks[3]]
                        is_imm = toks[4] == ".imm"
                        rhs = int(toks[5], 0) if is_imm else reg_map[toks[5]]
                        if mn == ".mov":
                            raw_ir.append(("MOV_RI", dst, 0, rhs) if is_imm else ("MOV_RR", dst, rhs, 0))
                        elif mn == ".add":
                            raw_ir.append(("ADD_RI", dst, 0, rhs) if is_imm else ("ADD_RR", dst, rhs, 0))
                        elif mn == ".sub":
                            raw_ir.append(("SUB_RI", dst, 0, rhs) if is_imm else ("SUB_RR", dst, rhs, 0))
                        elif mn == ".cmp":
                            raw_ir.append(("CMP_RI", dst, 0, rhs) if is_imm else ("CMP_RR", dst, rhs, 0))
                        else:
                            raise AssertionError(f"unexpected x86_64 insn: {s}")
                OP = {"MOV_RI": 1, "MOV_RR": 2, "ADD_RR": 3, "ADD_RI": 4, "SUB_RR": 5,
                      "SUB_RI": 6, "CMP_RR": 8, "CMP_RI": 9, "JCC": 10, "JMP": 11, "RET": 12}
                out_insns = []
                for nm, a, b, im in raw_ir:
                    if nm in ("JCC", "JMP"):
                        im = addr_to_pc[im]
                    out_insns.append((OP[nm], a, b, im))
                return out_insns

            def build_stage8_bundle(insns, n_args, pre_facts, want_row):
                """Symbolically execute `insns` into a complete Stage-8 `(prog, states, certs)` bundle."""
                row_pool = []
                certs_buf = bytearray()
                # Reserve a 16-byte header at offset 0 of certs so every real cert offset >= 16 (> 0)
                certs_buf += bytes(16)

                def alloc_rows(rlist):
                    idx = len(row_pool)
                    row_pool.extend(rlist)
                    return idx

                def add_cert(facts, goal_row):
                    off = len(certs_buf)
                    certs_buf.extend(build_farkas_cert(facts, goal_row))
                    return off

                def jcc_guard(cond, side, fa, fb):
                    # Matches `jcc_mode`/`jcc_bias` exactly
                    if cond == 0:
                        return (r_sub(fb, fa) if side == 0 else r_sub(fa, fb)), (1 if side == 0 else 0)
                    if cond == 1:
                        return (r_sub(fa, fb) if side == 0 else r_sub(fb, fa)), (0 if side == 0 else 1)
                    if cond == 2:
                        return (r_sub(fb, fa) if side == 0 else r_sub(fa, fb)), (0 if side == 0 else 1)
                    if cond == 3:
                        return (r_sub(fa, fb) if side == 0 else r_sub(fb, fa)), (1 if side == 0 else 0)
                    return None, 0

                def can_refute(facts, goal_row):
                    if goal_row[0] < 0 and all(x == 0 for x in goal_row[1:32]):
                        return True
                    sys_lin = [klin.Facts.norm(to_klin(f)) for f in facts] + [klin.Facts.norm(to_klin(goal_row))]
                    return prove.refutation(sys_lin, seed=-1) is not None

                # Zero row at pool index 0 (so `rows_off` points to a valid 512 B row)
                alloc_rows([r_const(0)])
                init_regs = [r_var(i + 1) if i < n_args else r_const(0) for i in range(8)]
                init_reg_row = alloc_rows(init_regs)
                init_fact_row = alloc_rows(pre_facts)
                state_recs = []
                # Worklist in topological BFS order so every `succ > si`!
                # Each entry: dict(pc, regs, reg_row, facts, fact_row, flags, flag_row, flag_valid)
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
                            nregs[dst] = r_const(imm)
                        elif op == 2:
                            nregs[dst] = list(st["regs"][src])
                        elif op == 3:
                            nregs[dst] = r_add(st["regs"][dst], st["regs"][src])
                        elif op == 4:
                            nregs[dst] = r_add(st["regs"][dst], r_const(imm))
                        elif op == 5:
                            nregs[dst] = r_sub(st["regs"][dst], st["regs"][src])
                        else:
                            nregs[dst] = r_sub(st["regs"][dst], r_const(imm))
                        if op in (3, 4, 5, 6):
                            lo_g = r_neg(nregs[dst]); lo_g[0] -= 1  # -out - 1 >= 0
                            hi_g = list(nregs[dst]); hi_g[0] -= (1 << 64)  # out - 2^64 >= 0
                            hdr["cert0"] = add_cert(st["facts"], lo_g)
                            hdr["cert1"] = add_cert(st["facts"], hi_g)
                        s_rrow = alloc_rows(nregs)
                        hdr["succ0"] = len(work)
                        work.append({
                            "pc": st["pc"] + 1, "regs": nregs, "reg_row": s_rrow,
                            "facts": st["facts"], "fact_row": st["fact_row"],
                            "flags": st["flags"], "flag_row": st["flag_row"],
                            "flag_valid": st["flag_valid"],
                        })
                    elif op in (8, 9):
                        fa = list(st["regs"][dst])
                        fb = list(st["regs"][src]) if op == 8 else r_const(imm)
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
                            if dst == 4:
                                # EQ: side 0 adds `a - b >= 0` & `b - a >= 0`, side 1 keeps facts
                                if side == 0:
                                    nfacts = list(st["facts"]) + [r_sub(fa, fb), r_sub(fb, fa)]
                                    nfrow = alloc_rows(nfacts)
                                else:
                                    nfacts = st["facts"]
                                    nfrow = st["fact_row"]
                                hdr[f"succ{side}"] = len(work)
                                work.append({
                                    "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                                    "facts": nfacts, "fact_row": nfrow,
                                    "flags": st["flags"], "flag_row": st["flag_row"],
                                    "flag_valid": st["flag_valid"],
                                })
                            else:
                                g_base, g_bias = jcc_guard(dst, side, fa, fb)
                                guard_row = list(g_base); guard_row[0] -= g_bias
                                if can_refute(st["facts"], guard_row):
                                    hdr[f"succ{side}"] = DEAD
                                    hdr[f"cert{side}"] = add_cert(st["facts"], guard_row)
                                else:
                                    nfacts = list(st["facts"]) + [guard_row]
                                    nfrow = alloc_rows(nfacts)
                                    hdr[f"succ{side}"] = len(work)
                                    work.append({
                                        "pc": exp_pc, "regs": st["regs"], "reg_row": st["reg_row"],
                                        "facts": nfacts, "fact_row": nfrow,
                                        "flags": st["flags"], "flag_row": st["flag_row"],
                                        "flag_valid": st["flag_valid"],
                                    })
                    elif op == 11:
                        hdr["succ0"] = len(work)
                        work.append({
                            "pc": imm, "regs": st["regs"], "reg_row": st["reg_row"],
                            "facts": st["facts"], "fact_row": st["fact_row"],
                            "flags": st["flags"], "flag_row": st["flag_row"],
                            "flag_valid": st["flag_valid"],
                        })
                    elif op == 12:
                        # Prove `reg[0] == want_row` via `want - r0 - 1 >= 0` (lo) & `r0 - want - 1 >= 0` (hi)
                        g_lo = r_sub(want_row, st["regs"][0]); g_lo[0] -= 1
                        g_hi = r_sub(st["regs"][0], want_row); g_hi[0] -= 1
                        hdr["cert0"] = add_cert(st["facts"], g_lo)
                        hdr["cert1"] = add_cert(st["facts"], g_hi)
                    state_recs.append(hdr)
                    si += 1

                n_states = len(state_recs)
                rows_off = n_states * 64
                want_off = 32 + len(insns) * 16
                pre_off = want_off + 512
                prog_b = bytearray()
                prog_b += struct.pack("<IIIIIIII", len(insns), n_args, len(pre_facts), n_states, want_off, pre_off, rows_off, 0)
                for (op, dst, src, imm) in insns:
                    prog_b += struct.pack("<IIII", op, dst, src, imm)
                prog_b += enc_row95(want_row)
                for pf in pre_facts:
                    prog_b += enc_row95(pf)

                states_b = bytearray()
                for h in state_recs:
                    states_b += struct.pack(
                        "<IIIIIIIIII6I",
                        h["pc"], h["n_facts"], h["reg_row"], h["flag_row"], h["fact_row"],
                        h["flag_valid"], h["succ0"], h["succ1"], h["cert0"], h["cert1"],
                        0, 0, 0, 0, 0, 0,
                    )
                for r in row_pool:
                    states_b += enc_row95(r)
                return bytes(prog_b), bytes(states_b), bytes(certs_buf)

            # ---- 4 real Ode programs compiled to real x86-64 AND arm64 ELF `.o` binaries ----
            real_programs = [
                (
                    "add3_plus7",
                    3,
                    """\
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
""",
                    [
                        [0, 1] + [0] * 30, [10**9, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [10**9, 0, -1] + [0] * 29,
                        [0, 0, 0, 1] + [0] * 28, [10**9, 0, 0, -1] + [0] * 28,
                    ],
                    [7, 1, 1, 1] + [0] * 28,
                ),
                (
                    "guarded_sub_dead",
                    2,
                    """\
fn guarded_sub_dead(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000, b <= a
    returns a - b
    trace depends on a, b
    stack 0
{
    if a < b { return 999 }
    return a - b
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                        [0, 1, -1] + [0] * 29,
                    ],
                    [0, 1, -1] + [0] * 29,
                ),
                (
                    "branch_both_live",
                    2,
                    """\
fn branch_both_live(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a < b {
        let d: u64 := b - a
        let t: u64 := a + a
        return t + d
    }
    let d2: u64 := a - b
    let t2: u64 := b + b
    return t2 + d2
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                    ],
                    [0, 1, 1] + [0] * 29,
                ),
                (
                    "eq_branch_post",
                    2,
                    """\
fn eq_branch_post(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a != b {
        return a + b
    }
    return a + a
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                    ],
                    [0, 1, 1] + [0] * 29,
                ),
            ]

            # The decoder written in Ode (the task `verifier_arm64_decode`), packed for this machine and run on it.
            import test_arm64_decode_task as t8
            decoder = None
            if t8.HOST and t8.CC:
                dec_obj, dec_res = t8.pack(t8.HOST, d)
                self.assertEqual(dec_res["verdict"], "shown")
                decoder = t8.Native(dec_obj, d, tag="s8")

            cases = []  # (label, prog_bytes, states_bytes, certs_bytes, expect_ok)
            decoded_bundles = {}
            for name, n_args, src_txt, pre_f, want_r in real_programs:
                for tgt in ("x86_64", "arm64"):
                    insns = decode_real_elf_to_stage8(src_txt, name, tgt)
                    pb, sb, cb = build_stage8_bundle(insns, n_args, pre_f, want_r)
                    cases.append((f"real_{name}_{tgt}", pb, sb, cb, 1))
                    decoded_bundles[(name, tgt)] = (pb, sb, cb)
                    if tgt == "arm64" and decoder is not None:
                        # The same AArch64 code, read by the decoder in Ode: two records for each instruction (128 for
                        # the block of 64), which say what the decoder in Python says, and which Stage 8 takes as well.
                        with open(os.path.join(d, f"tgt_{name}_arm64.o"), "rb") as f:
                            text = bytes(ode_audit.parse_elf64(f.read())["by_name"][".text"][0]["body"])
                        words = list(struct.unpack(f"<{len(text) // 4}I", text))
                        recs = decoder.records(words)
                        self.assertEqual(len(recs), 128)
                        self.assertEqual(t8.plain(recs, len(words)), [tuple(x) for x in insns])
                        pb2, sb2, cb2 = build_stage8_bundle(recs, n_args, pre_f, want_r)
                        self.assertEqual(struct.unpack_from("<I", pb2, 0)[0], 128)
                        cases.append((f"real_{name}_arm64_by_the_decoder_in_ode", pb2, sb2, cb2, 1))
            self.assertEqual(len(cases), 12 if decoder is not None else 8)

            # ---- 12 Adversarial Soundness Attacks (ALL 12 MUST return 0!) ----
            # Base bundles for targeted surgical attacks
            pb_add, sb_add, cb_add = decoded_bundles[("add3_plus7", "arm64")]
            pb_dead, sb_dead, cb_dead = decoded_bundles[("guarded_sub_dead", "arm64")]
            pb_br, sb_br, cb_br = decoded_bundles[("branch_both_live", "arm64")]

            n_st_add = struct.unpack_from("<I", pb_add, 12)[0]
            add_si = next(
                i for i in range(n_st_add)
                if struct.unpack_from("<I", pb_add, 32 + struct.unpack_from("<I", sb_add, i * 64)[0] * 16)[0] in (3, 4)
            )
            n_st_br = struct.unpack_from("<I", pb_br, 12)[0]
            sub_si = next(
                i for i in range(n_st_br)
                if struct.unpack_from("<I", pb_br, 32 + struct.unpack_from("<I", sb_br, i * 64)[0] * 16)[0] == 5
            )
            jcc_si = next(
                i for i in range(n_st_br)
                if struct.unpack_from("<I", pb_br, 32 + struct.unpack_from("<I", sb_br, i * 64)[0] * 16)[0] == 10
            )

            # Attack 1: Corrupt upper-overflow certificate (`cert1` of first ADD_RR) -> MUST refuse
            sb_a1 = bytearray(sb_add)
            struct.pack_into("<I", sb_a1, add_si * 64 + 36, 0)  # cert1_off = 0 (invalid)
            cases.append(("atk01_missing_add_hi_cert", pb_add, bytes(sb_a1), cb_add, 0))

            # Attack 2: Corrupt lower-underflow certificate (`cert0` of SUB_RR in branch_both_live) -> MUST refuse
            sb_a2 = bytearray(sb_br)
            struct.pack_into("<I", sb_a2, sub_si * 64 + 32, 0)
            cases.append(("atk02_missing_sub_lo_cert", pb_br, bytes(sb_a2), cb_br, 0))

            # Attack 3: Fabricate a premise row in cert (modify constant term of a premise row in certs) -> MUST refuse
            cb_a3 = bytearray(cb_add)
            c0_add = struct.unpack_from("<I", sb_add, add_si * 64 + 32)[0]
            ni_add = struct.unpack_from("<I", cb_a3, c0_add)[0]
            pad_add = ((ni_add * 4 + 15) // 16) * 16
            cb_a3[c0_add + 16 + pad_add] ^= 1
            cases.append(("atk03_fabricated_premise_row", pb_add, sb_add, bytes(cb_a3), 0))

            # Attack 4: Corrupt an unchanged register across ADD_RR (violates regs_frame95) -> MUST refuse
            sb_a4 = bytearray(sb_add)
            rows_off_add = struct.unpack_from("<I", pb_add, 24)[0]
            succ_add = struct.unpack_from("<I", sb_a4, add_si * 64 + 24)[0]
            succ_rrow = struct.unpack_from("<I", sb_a4, succ_add * 64 + 8)[0]
            sb_a4[rows_off_add + (succ_rrow + 5) * 512] ^= 1
            cases.append(("atk04_unframed_reg_corrupt", pb_add, bytes(sb_a4), cb_add, 0))

            # Attack 5: Cyclic / backward state transition (`succ0 <= si`) -> MUST refuse
            sb_a5 = bytearray(sb_add)
            struct.pack_into("<I", sb_a5, add_si * 64 + 24, add_si)  # self-loop!
            cases.append(("atk05_cyclic_self_loop", pb_add, bytes(sb_a5), cb_add, 0))

            # Attack 6: False dead-branch claim (mark live branch in branch_both_live as DEAD with wrong cert) -> MUST refuse
            sb_a6 = bytearray(sb_br)
            struct.pack_into("<I", sb_a6, jcc_si * 64 + 24, DEAD)
            struct.pack_into("<I", sb_a6, jcc_si * 64 + 32, 16)
            cases.append(("atk06_false_dead_branch", pb_br, bytes(sb_a6), cb_br, 0))

            # Attack 7: Wrong return postcondition (`want_row` changed from `a+b+c+7` to `a+b+c+8`) -> MUST refuse
            pb_a7 = bytearray(pb_add)
            want_off_add = struct.unpack_from("<I", pb_a7, 16)[0]
            struct.pack_into("<Q", pb_a7, want_off_add, 8)
            cases.append(("atk07_wrong_want_row", bytes(pb_a7), sb_add, cb_add, 0))

            # Attack 8: Inverted JCC condition (flip `ult(0)` -> `uge(1)` in `branch_both_live`!) -> MUST refuse
            pb_a8 = bytearray(pb_br)
            jcc_pc = struct.unpack_from("<I", sb_br, jcc_si * 64)[0]
            cur_cond = struct.unpack_from("<I", pb_a8, 32 + jcc_pc * 16 + 4)[0]
            struct.pack_into("<I", pb_a8, 32 + jcc_pc * 16 + 4, cur_cond ^ 1)
            cases.append(("atk08_inverted_jcc_guard", bytes(pb_a8), sb_br, cb_br, 0))

            # Attack 9: Missing CMP before JCC (`flag_valid = 0`) -> MUST refuse
            sb_a9 = bytearray(sb_br)
            struct.pack_into("<I", sb_a9, jcc_si * 64 + 20, 0)
            cases.append(("atk09_jcc_without_cmp", pb_br, bytes(sb_a9), cb_br, 0))

            # Attack 10: Forged entry register (`reg[0] = 0` instead of `v_1` at state 0) -> MUST refuse
            sb_a10 = bytearray(sb_add)
            r0_row_add = struct.unpack_from("<I", sb_a10, 8)[0]
            struct.pack_into("<Q", sb_a10, rows_off_add + r0_row_add * 512 + 16, 0)  # zero out v_1 coeff
            cases.append(("atk10_forged_entry_reg", pb_add, bytes(sb_a10), cb_add, 0))

            # Attack 11: Drop a precondition from state 0's `facts` (`n_facts = n_pre - 1`) -> MUST refuse
            sb_a11 = bytearray(sb_add)
            struct.pack_into("<I", sb_a11, 4, struct.unpack_from("<I", sb_a11, 4)[0] - 1)
            cases.append(("atk11_dropped_precond", pb_add, bytes(sb_a11), cb_add, 0))

            # Attack 12: Swap cert0 and cert1 on ADD_RR (valid Farkas proof, WRONG negated goal!) -> MUST refuse
            sb_a12 = bytearray(sb_add)
            c0_v, c1_v = struct.unpack_from("<II", sb_a12, add_si * 64 + 32)
            struct.pack_into("<II", sb_a12, add_si * 64 + 32, c1_v, c0_v)
            cases.append(("atk12_wrong_cert_goal", pb_add, bytes(sb_a12), cb_add, 0))

            # Write all binary test bundles (the real decoded ELF programs + 12 adversarial attacks) to disk
            n_real, n_attacks = sum(1 for c in cases if c[4] == 1), sum(1 for c in cases if c[4] == 0)
            self.assertEqual(n_attacks, 12)
            manifest = []
            for idx, (label, pb, sb, cb, exp) in enumerate(cases):
                pp = os.path.join(d, f"c{idx}_p.bin")
                sp = os.path.join(d, f"c{idx}_s.bin")
                cp = os.path.join(d, f"c{idx}_c.bin")
                with open(pp, "wb") as f:
                    f.write(pb)
                with open(sp, "wb") as f:
                    f.write(sb)
                with open(cp, "wb") as f:
                    f.write(cb)
                manifest.append((label, pp, len(pb), sp, len(sb), cp, len(cb), exp))

            def stage8_c_body(fn_call):
                lines = [
                    "    struct timespec t0, t1;",
                    "    clock_gettime(CLOCK_MONOTONIC, &t0);",
                ]
                for idx, (label, pp, pn, sp, sn, cp, cn, exp) in enumerate(manifest):
                    lines.append(f"    {{ /* {label} (expect {exp}) */")
                    lines.append(f'        uint8_t *pb = read_all("{pp}", {pn});')
                    lines.append(f'        uint8_t *sb = read_all("{sp}", {sn});')
                    lines.append(f'        uint8_t *cb = read_all("{cp}", {cn});')
                    lines.append(f"        uint64_t got = {fn_call}(pb, {pn}, sb, {sn}, cb, {cn});")
                    lines.append(f'        if (got != {exp}ULL) {{ fprintf(stderr, "FAIL {label}: got=%llu want={exp}\\n", (unsigned long long)got); return 1; }}')
                    lines.append("        free(pb); free(sb); free(cb);")
                    lines.append("    }")
                lines.append("    clock_gettime(CLOCK_MONOTONIC, &t1);")
                lines.append("    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;")
                lines.append(f'    fprintf(stderr, "stage8_native: {n_real}/{n_real} real ELF progs + {n_attacks}/{n_attacks} attacks OK in %.3f ms\\n", ms);')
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
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if IS_LINUX_X86 and cc:
                sym = syms["x86_64"]
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
uint64_t {sym}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
int main(void) {{
{stage8_c_body(sym)}
    puts("verifier_stage8_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s8.c")
                exe_p = os.path.join(d, "run_s8")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage8_x86: OK")

            elif IS_MAC_ARM64 and shutil.which("clang"):
                with open(objs["arm64"], "rb") as f:
                    b = f.read()
                e_shoff = struct.unpack_from("<Q", b, 40)[0]
                e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", b, 58)
                secs = [struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize) for i in range(e_shnum)]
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
                bin_p = os.path.join(d, "s8_arm64.bin")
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
typedef uint64_t (*s8_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
static s8_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = read_all(path, n);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s8_fn_t)((uint8_t *)p + entry_off);
}}
int main(void) {{
    s8_fn_t fn_s8 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage8_c_body("fn_s8")}
    puts("verifier_stage8_arm64: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s8_arm64.c")
                exe_p = os.path.join(d, "run_s8_arm64")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage8_arm64: OK")


if __name__ == "__main__":
    unittest.main()
