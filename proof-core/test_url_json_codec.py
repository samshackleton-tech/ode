#!/usr/bin/env python3
"""Causal and native-execution test suite for the RFC 3986 URL Percent-Decoder
and RFC 8259 §7 JSON String Validator/Unescaper
(`proof-core/examples/codecs/url_json_codec.ode`).

Dual-verifies all 4 exported kernels (`url_pct_decoded_len`,
`url_pct_decode_eq`, `json_str_valid_and_len`, `json_str_unescape_eq`) under
both Lean 4 `odeverify` and standalone Rust `ode-verify2` across x86-64 and
AArch64 with identical nameless contract IDs, and runs the compiled machine
code natively on x86-64 Linux and Apple Silicon AArch64.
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
SRC = os.path.join(HERE, "examples", "codecs", "url_json_codec.ode")

for p in (HERE, LANG):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
IS_MAC_ARM = platform.system() == "Darwin" and platform.machine() in ("arm64", "aarch64")

EXPECTED_CONTRACTS = {
    "url_pct_decoded_len":    "l4xzvv6nomhdfcwkgq5uhi45mazxnhdc4rgqjyvyo3mannryrw3q",
    "url_pct_decode_eq":      "sjxpgnxciopgkmchbkvxxoj5cnz73vwl5gn3cosciirtcdydtcda",
    "json_str_valid_and_len": "ud3hrbjkmcwzhtsphs46kflei5eo3o3plketug6y4gbojmxxcuaq",
    "json_str_unescape_eq":   "polr5kzvcixrd5whyrvllpkoxzsb7h47dqorw43njrhfphk4paxa",
}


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


class UrlJsonCodecTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
    def test_url_json_codec_dual_verify_and_native_execution(self):
        self.assertTrue(os.path.isfile(SRC))
        fns = list(EXPECTED_CONTRACTS.keys())
        with tempfile.TemporaryDirectory(prefix="ode_url_json_") as d:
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

            # (label, encoded_bytes, expected_decoded_or_None_if_invalid)
            url_cases = [
                ("empty", b"", b""),
                ("plain_path", b"/api/v1/items?a=1&b=2", b"/api/v1/items?a=1&b=2"),
                ("traversal_smuggle", b"/%2e%2e%2fetc%2Fpasswd", b"/../etc/passwd"),
                ("mixed_hex_and_nul", b"%00%0a%20%7F%ff%AB", b"\x00\n \x7f\xff\xab"),
                ("double_pct", b"%252e", b"%2e"),
                ("bad_trailing_pct", b"abc%", None),
                ("bad_short_pct", b"abc%2", None),
                ("bad_non_hex_hi", b"abc%G0", None),
                ("bad_non_hex_lo", b"abc%2z", None),
                ("bad_raw_space", b"a b", None),
                ("bad_raw_ctrl", b"a\x01b", None),
                ("bad_raw_del", b"a\x7fb", None),
            ]

            # (label, raw_json_bytes, expected_utf8_or_None_if_invalid)
            json_cases = [
                ("empty_str", b'""', b""),
                ("plain_ascii", b'"hello, world!"', b"hello, world!"),
                ("all_8_simple_escapes", rb'"\"\\\/\b\f\n\r\t"', b'"\\/\x08\x0c\n\r\t'),
                ("u_ascii_1byte", rb'"\u0041\u0000\u007f"', b"A\x00\x7f"),
                ("u_2byte_utf8", rb'"caf\u00e9 \u0080\u07ff"', "café \u0080\u07ff".encode("utf-8")),
                ("u_3byte_bmp", rb'"\u0800\u20ac\ud7ff\ue000\ufffd"', "\u0800€\ud7ff\ue000\ufffd".encode("utf-8")),
                ("u_4byte_emoji_surrogate", rb'"hi \ud83d\ude00!"', "hi 😀!".encode("utf-8")),
                ("u_4byte_min_max_surrogate", rb'"\uD800\uDC00\uDBFF\uDFFF"', "\U00010000\U0010ffff".encode("utf-8")),
                ("mixed_all", rb'"path\/to\n\"\u00e9\u20AC\uD83D\uDE80"', 'path/to\n"é€🚀'.encode("utf-8")),
                # Invalid RFC 8259 strings (all MUST fail!)
                ("bad_empty_buf", b"", None),
                ("bad_single_quote", b'"', None),
                ("bad_missing_open_quote", b'abc"', None),
                ("bad_missing_close_quote", b'"abc', None),
                ("bad_unescaped_quote", b'"a"b"', None),
                ("bad_unescaped_nul", b'"a\x00b"', None),
                ("bad_unescaped_newline", b'"a\nb"', None),
                ("bad_unescaped_us", b'"a\x1fb"', None),
                ("bad_trailing_backslash", b'"abc\\"', None),
                ("bad_unknown_esc_x", rb'"\x41"', None),
                ("bad_unknown_esc_a", rb'"\a"', None),
                ("bad_short_u", rb'"\u123"', None),
                ("bad_nonhex_u", rb'"\u123g"', None),
                ("bad_lone_high_eof", rb'"\ud83d"', None),
                ("bad_lone_high_ascii", rb'"\ud83dabc"', None),
                ("bad_lone_high_followed_by_bmp", rb'"\ud83d\u0041"', None),
                ("bad_two_high_surrogates", rb'"\ud83d\ud83d"', None),
                ("bad_lone_low_surrogate", rb'"\udc00"', None),
                ("bad_lone_low_max", rb'"\udfff"', None),
            ]

            if IS_LINUX_X86:
                f_ulen = syms[("url_pct_decoded_len", host_arch)]
                f_ueq = syms[("url_pct_decode_eq", host_arch)]
                f_jlen = syms[("json_str_valid_and_len", host_arch)]
                f_jeq = syms[("json_str_unescape_eq", host_arch)]
                fn_decls = [
                    f"extern uint64_t {f_ulen}(const uint8_t*, uint64_t);",
                    f"extern uint64_t {f_ueq}(const uint8_t*, uint64_t, const uint8_t*, uint64_t);",
                    f"extern uint64_t {f_jlen}(const uint8_t*, uint64_t);",
                    f"extern uint64_t {f_jeq}(const uint8_t*, uint64_t, const uint8_t*, uint64_t);",
                ]
                setup_jit = ""
            else:
                f_ulen, f_ueq, f_jlen, f_jeq = "f_ulen", "f_ueq", "f_jlen", "f_jeq"
                fn_decls = [
                    "#include <sys/mman.h>",
                    "#include <libkern/OSCacheControl.h>",
                    "#include <pthread.h>",
                    "typedef uint64_t (*len_t)(const uint8_t*, uint64_t);",
                    "typedef uint64_t (*eq_t)(const uint8_t*, uint64_t, const uint8_t*, uint64_t);",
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
                    ("f_ulen", "url_pct_decoded_len", "len_t"),
                    ("f_ueq", "url_pct_decode_eq", "eq_t"),
                    ("f_jlen", "json_str_valid_and_len", "len_t"),
                    ("f_jeq", "json_str_unescape_eq", "eq_t"),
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

            checks = 0
            for lbl, enc, dec in url_cases:
                want_len = len(enc) + 1 if dec is None else len(dec)
                c_lines.append(f"    {{ const uint8_t e[] = {{ {_c_bytes(enc)} }};")
                c_lines.append(f'      if ({f_ulen}(e, {len(enc)}) != {want_len}ULL) {{ fprintf(stderr, "FAIL url_len {lbl}\\n"); return 1; }}')
                checks += 1
                if dec is not None:
                    c_lines.append(f"      const uint8_t p[] = {{ {_c_bytes(dec)} }};")
                    c_lines.append(f'      if ({f_ueq}(e, {len(enc)}, p, {len(dec)}) != 1ULL) {{ fprintf(stderr, "FAIL url_eq {lbl}\\n"); return 1; }}')
                    checks += 1
                    # Negative control: mismatch length or flipped byte MUST return 0
                    bad_p = (dec[:-1] + bytes([dec[-1] ^ 1])) if dec else b"x"
                    c_lines.append(f"      const uint8_t bp[] = {{ {_c_bytes(bad_p)} }};")
                    c_lines.append(f'      if ({f_ueq}(e, {len(enc)}, bp, {len(bad_p)}) != 0ULL) {{ fprintf(stderr, "FAIL url_neq {lbl}\\n"); return 1; }}')
                    checks += 1
                else:
                    c_lines.append(f'      if ({f_ueq}(e, {len(enc)}, e, {len(enc)}) != 0ULL) {{ fprintf(stderr, "FAIL url_bad_eq {lbl}\\n"); return 1; }}')
                    checks += 1
                c_lines.append("    }")

            for lbl, raw, dec in json_cases:
                want_len = len(raw) + 1 if dec is None else len(dec)
                c_lines.append(f"    {{ const uint8_t r[] = {{ {_c_bytes(raw)} }};")
                c_lines.append(f'      if ({f_jlen}(r, {len(raw)}) != {want_len}ULL) {{ fprintf(stderr, "FAIL json_len {lbl}\\n"); return 1; }}')
                checks += 1
                if dec is not None:
                    c_lines.append(f"      const uint8_t p[] = {{ {_c_bytes(dec)} }};")
                    c_lines.append(f'      if ({f_jeq}(r, {len(raw)}, p, {len(dec)}) != 1ULL) {{ fprintf(stderr, "FAIL json_eq {lbl}\\n"); return 1; }}')
                    checks += 1
                    bad_p = (dec[:-1] + bytes([dec[-1] ^ 1])) if dec else b"x"
                    c_lines.append(f"      const uint8_t bp[] = {{ {_c_bytes(bad_p)} }};")
                    c_lines.append(f'      if ({f_jeq}(r, {len(raw)}, bp, {len(bad_p)}) != 0ULL) {{ fprintf(stderr, "FAIL json_neq {lbl}\\n"); return 1; }}')
                    checks += 1
                else:
                    c_lines.append(f'      if ({f_jeq}(r, {len(raw)}, r, {len(raw)}) != 0ULL) {{ fprintf(stderr, "FAIL json_bad_eq {lbl}\\n"); return 1; }}')
                    checks += 1
                c_lines.append("    }")

            c_lines.extend([
                "    clock_gettime(CLOCK_MONOTONIC, &t1);",
                "    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;",
                f'    fprintf(stderr, "url_json_codec_native ({host_arch}): {len(url_cases)} URL + {len(json_cases)} JSON cases ({checks} native checks) OK in %.3f ms\\n", ms);',
                '    puts("url_json_codec_native: OK");',
                "    return 0;",
                "}",
            ])

            c_path = os.path.join(d, "run_url_json.c")
            exe_path = os.path.join(d, "run_url_json")
            with open(c_path, "w", encoding="utf-8") as cf:
                cf.write("\n".join(c_lines))
            link_objs = [objs[(fn, host_arch)] for fn in fns] if IS_LINUX_X86 else []
            subprocess.run(["cc", "-O2", c_path] + link_objs + ["-o", exe_path], check=True)
            r = subprocess.run([exe_path], check=True, capture_output=True, text=True)
            self.assertEqual(r.stdout.strip(), "url_json_codec_native: OK")
            if r.stderr.strip():
                sys.stderr.write(r.stderr)


if __name__ == "__main__":
    unittest.main()
