#!/usr/bin/env python3
"""Causal and native-execution test suite for the Constant-Time 4-Way SIMD
CRC-32 / CRC-32C and RFC 1951 DEFLATE / RFC 1952 GZIP Core Kernels
(`proof-core/examples/crc_deflate/crc_deflate_core.ode`).

Dual-verifies all 7 exported kernels (14 target builds) under both Lean 4
`odeverify` and standalone Rust `ode-verify2` across x86-64 and AArch64, and
executes the compiled machine code natively on x86-64 Linux and Apple Silicon
against Python `zlib.crc32`, RFC 3720 CRC-32C, `gzip.compress`, and verbatim
RFC 1951 tables.
"""
import concurrent.futures
import gzip
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LANG = os.path.join(ROOT, "lang")
SRC = os.path.join(HERE, "examples", "crc_deflate", "crc_deflate_core.ode")

for p in (HERE, LANG):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
IS_MAC_ARM = platform.system() == "Darwin" and platform.machine() in ("arm64", "aarch64")

PORTABLE_CONTRACTS = {
    "deflate_stored_next":       "disrxnoq75nf5enekfknvyteroukect3dyt5m75ehizmt6y6s2za",
    "deflate_len_decode":        "kbyyjcx3jxrdxlvvbj2ryry55l55uw7ue4atpxpvcinct3dnlv6q",
    "deflate_dist_decode":       "hf5qoojrfx4hdvwasjjja47sraayyjehmwrwxeabuda75ctzd3kq",
    "deflate_lz77_decoded_size": "g6mdru4qgpog5k2xj7piycpfnsh7l4btbttiri5qjogsuq2nnaqa",
    "gzip_header_skip":          "lmxtmrpxd4trvvvdzcaefuwc6nuqjzxkgxz44yj5qb6dq6cbqawa",
}
SIMD_CONTRACTS = {
    ("crc32_byte_4way", "x86_64"): "sucfscdepwgo3esabgf7zozisq767n7rcyqi7gpbgzhx4v34skua",
    ("crc32_byte_4way", "arm64"):  "4zyptgww4dxzeov2fivm7re7u5hqa3dw6fbbqxgthfxvot235xra",
    ("crc32_word_4way", "x86_64"): "ikhzduxrrncnt42gcz7np6xzitwhzrfdd2xlce6oxp66z5ukrozq",
    ("crc32_word_4way", "arm64"):  "m2lkqxgltl42wzayvo67uji2uyizdkczuvpeco3uemccjmqbi4qa",
}
ALL_FNS = [
    "crc32_byte_4way", "crc32_word_4way",
    "deflate_stored_next", "deflate_len_decode", "deflate_dist_decode",
    "deflate_lz77_decoded_size", "gzip_header_skip",
]


def _ref_crc32(data: bytes, poly: int) -> int:
    c = 0xFFFFFFFF
    for b in data:
        c ^= b
        for _ in range(8):
            c = (c >> 1) ^ (poly if (c & 1) else 0)
    return c ^ 0xFFFFFFFF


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
    exp = PORTABLE_CONTRACTS.get(fn) or SIMD_CONTRACTS[(fn, arch)]
    res = ode_audit.audit_binary(obj, proof_path=prf, expect_contract=exp, verifier="both")
    return fn, arch, obj, res


def _c_bytes(b: bytes) -> str:
    return ", ".join(str(x) for x in b) if b else "0"


class CrcDeflateTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
    def test_crc_deflate_dual_verify_and_native_execution(self):
        self.assertTrue(os.path.isfile(SRC))
        with tempfile.TemporaryDirectory(prefix="ode_crc_deflate_") as d:
            tasks = [
                (fn, arch, os.path.join(d, f"{fn}_{arch}.o"), os.path.join(d, f"{fn}_{arch}.proof"))
                for fn in ALL_FNS for arch in ("x86_64", "arm64")
            ]
            objs, syms, cids = {}, {}, {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=7) as pool:
                for fn, arch, obj, res in pool.map(_pack_kernel, tasks):
                    self.assertEqual(res["verdict"], "shown", f"{fn}/{arch}: {res}")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res["verifiers"]["verify2"]["ok"])
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    objs[(fn, arch)] = obj
                    syms[(fn, arch)] = res["symbol"]
                    cids[(fn, arch)] = res["contract_b32"]
            for fn in PORTABLE_CONTRACTS:
                self.assertEqual(cids[(fn, "x86_64")], cids[(fn, "arm64")], f"cross-arch ID mismatch on {fn}")

            if not ((IS_LINUX_X86 or IS_MAC_ARM) and shutil.which("cc")):
                return

            host_arch = "x86_64" if IS_LINUX_X86 else "arm64"

            # 4 independent test messages streamed simultaneously across the 4 SIMD lanes
            msgs = [
                b"",
                b"a",
                b"123456789",
                b"The quick brown fox jumps over the lazy dog",
            ]
            ieee_want = [zlib.crc32(m) & 0xFFFFFFFF for m in msgs]
            crc32c_want = [_ref_crc32(m, 0x82F63B78) for m in msgs]
            self.assertEqual(ieee_want[2], 0xCBF43926)
            self.assertEqual(crc32c_want[2], 0xE3069283)

            # RFC 1951 §3.2.5 verbatim length & distance tables
            len_base = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
                        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
            len_extra = [0]*8 + [1]*4 + [2]*4 + [3]*4 + [4]*4 + [5]*4 + [0]
            dist_base = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
                         257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
            dist_extra = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
                          7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

            # Real Python raw DEFLATE stored block via zlib
            co = zlib.compressobj(level=0, wbits=-15)
            stored_hello = co.compress(b"hello world") + co.flush()
            stored_bad_nlen = bytearray(stored_hello)
            stored_bad_nlen[3] ^= 1
            stored_bad_btype = bytearray(stored_hello)
            stored_bad_btype[0] = 0x03  # BTYPE = 01 (fixed), not stored!

            # Real Python gzip.compress payloads + full optional-field header
            gz_min = gzip.compress(b"hello gzip")
            gz_full = bytearray(b"\x1f\x8b\x08\x1e\x00\x00\x00\x00\x00\x03")  # FEXTRA|FNAME|FCOMMENT|FHCRC
            gz_full += struct.pack("<H", 3) + b"XYZ"     # FEXTRA
            gz_full += b"file.txt\x00"                   # FNAME
            gz_full += b"note\x00"                       # FCOMMENT
            gz_full += b"\xaa\xbb"                       # FHCRC
            gz_full_off = len(gz_full)
            gz_full += b"\x03\x00" + b"\x00" * 8         # empty deflate + 8-byte trailer
            gz_bad_res = bytearray(gz_min)
            gz_bad_res[3] = 0x20                         # reserved FLG bit 5 set!
            gz_bad_cstr = bytearray(b"\x1f\x8b\x08\x08\x00\x00\x00\x00\x00\x03no_nul" + b"\x00" * 8)
            gz_bad_cstr[-8:] = b"\x01" * 8               # no NUL anywhere before trailer!

            # LZ77 token streams
            def tok_lit(b):
                return bytes((1, b, 0, 0))
            def tok_match(mlen, dist):
                return bytes((2, mlen - 3, dist & 0xFF, (dist >> 8) & 0xFF))
            tok_eob = bytes((0, 0, 0, 0))
            lz_rle = tok_lit(65) + tok_match(258, 1) + tok_match(100, 259) + tok_eob  # 1 + 258 + 100 = 359
            lz_bad_dist0 = tok_lit(65) + tok_match(3, 0) + tok_eob
            lz_bad_under = tok_lit(65) + tok_match(3, 2) + tok_eob
            lz_bad_win = tok_lit(65) + tok_match(3, 32769) + tok_eob
            lz_bad_trail = tok_lit(65) + tok_eob + tok_lit(66)

            if IS_LINUX_X86:
                f_b4 = syms[("crc32_byte_4way", host_arch)]
                f_w4 = syms[("crc32_word_4way", host_arch)]
                f_st = syms[("deflate_stored_next", host_arch)]
                f_ln = syms[("deflate_len_decode", host_arch)]
                f_ds = syms[("deflate_dist_decode", host_arch)]
                f_lz = syms[("deflate_lz77_decoded_size", host_arch)]
                f_gz = syms[("gzip_header_skip", host_arch)]
                fn_decls = [
                    f"extern void {f_b4}(uint32_t*, const uint32_t*, const uint32_t*, const uint32_t*);",
                    f"extern void {f_w4}(uint32_t*, const uint32_t*, const uint32_t*, const uint32_t*);",
                    f"extern uint64_t {f_st}(const uint8_t*, uint64_t, uint64_t);",
                    f"extern uint64_t {f_ln}(uint64_t);",
                    f"extern uint64_t {f_ds}(uint64_t);",
                    f"extern uint64_t {f_lz}(const uint8_t*, uint64_t, uint64_t);",
                    f"extern uint64_t {f_gz}(const uint8_t*, uint64_t);",
                ]
                setup_jit = ""
            else:
                f_b4, f_w4, f_st, f_ln, f_ds, f_lz, f_gz = "f_b4", "f_w4", "f_st", "f_ln", "f_ds", "f_lz", "f_gz"
                fn_decls = [
                    "#include <sys/mman.h>",
                    "#include <libkern/OSCacheControl.h>",
                    "#include <pthread.h>",
                    "typedef void (*crc4_t)(uint32_t*, const uint32_t*, const uint32_t*, const uint32_t*);",
                    "typedef uint64_t (*st_t)(const uint8_t*, uint64_t, uint64_t);",
                    "typedef uint64_t (*u1_t)(uint64_t);",
                    "typedef uint64_t (*gz_t)(const uint8_t*, uint64_t);",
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
                    ("f_b4", "crc32_byte_4way", "crc4_t"),
                    ("f_w4", "crc32_word_4way", "crc4_t"),
                    ("f_st", "deflate_stored_next", "st_t"),
                    ("f_ln", "deflate_len_decode", "u1_t"),
                    ("f_ds", "deflate_dist_decode", "u1_t"),
                    ("f_lz", "deflate_lz77_decoded_size", "st_t"),
                    ("f_gz", "gzip_header_skip", "gz_t"),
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
                "int main(void) {",
                setup_jit,
                "    struct timespec t0, t1;",
                "    clock_gettime(CLOCK_MONOTONIC, &t0);",
            ]
            # Test 4-way SIMD CRC-32 (IEEE) & CRC-32C (Castagnoli) streaming both word & byte kernels
            c_lines.append("    {")
            for idx, m in enumerate(msgs):
                c_lines.append(f"      const uint8_t m{idx}[] = {{ {_c_bytes(m)} }}; size_t l{idx} = {len(m)};")
            c_lines.extend([
                "      const uint8_t *ms[4] = {m0, m1, m2, m3}; size_t ls[4] = {l0, l1, l2, l3};",
                f"      const uint32_t want_ieee[4] = {{ {', '.join(hex(x) + 'U' for x in ieee_want)} }};",
                f"      const uint32_t want_c[4] = {{ {', '.join(hex(x) + 'U' for x in crc32c_want)} }};",
                "      const uint32_t polys[2] = { 0xEDB88320U, 0x82F63B78U };",
                "      const uint32_t *wants[2] = { want_ieee, want_c };",
                "      for (int p = 0; p < 2; p++) {",
                "        uint32_t params[12] = {1,1,1,1, 0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU, polys[p],polys[p],polys[p],polys[p]};",
                "        uint32_t st[4] = {0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU}, nxt[4], din[4];",
                "        size_t pos[4] = {0, 0, 0, 0};",
                "        for (;;) {",
                "          int any_w = 0;",
                "          for (int k = 0; k < 4; k++) {",
                "            if (pos[k] + 4 <= ls[k]) { memcpy(&din[k], ms[k] + pos[k], 4); any_w = 1; } else { din[k] = 0; }",
                "          }",
                "          if (!any_w) break;",
                f"          {f_w4}(nxt, st, din, params);",
                "          for (int k = 0; k < 4; k++) if (pos[k] + 4 <= ls[k]) { st[k] = nxt[k]; pos[k] += 4; }",
                "        }",
                "        for (;;) {",
                "          int any_b = 0;",
                "          for (int k = 0; k < 4; k++) {",
                "            if (pos[k] < ls[k]) { din[k] = ms[k][pos[k]]; any_b = 1; } else { din[k] = 0; }",
                "          }",
                "          if (!any_b) break;",
                f"          {f_b4}(nxt, st, din, params);",
                "          for (int k = 0; k < 4; k++) if (pos[k] < ls[k]) { st[k] = nxt[k]; pos[k] += 1; }",
                "        }",
                "        for (int k = 0; k < 4; k++) {",
                "          uint32_t got = st[k] ^ 0xFFFFFFFFU;",
                '          if (got != wants[p][k]) { fprintf(stderr, "FAIL crc p=%d k=%d got=%08x want=%08x\\n", p, k, got, wants[p][k]); return 1; }',
                "        }",
                "      }",
                "    }",
            ])

            # Exhaustive RFC 1951 length & distance tables
            for sym in range(250, 290):
                want = ((len_base[sym - 257] << 4) | len_extra[sym - 257]) if 257 <= sym <= 285 else 0
                c_lines.append(f'    if ({f_ln}({sym}) != {want}ULL) {{ fprintf(stderr, "FAIL len {sym}\\n"); return 1; }}')
            for code in range(0, 36):
                want = ((dist_base[code] << 4) | dist_extra[code]) if code < 30 else 0
                c_lines.append(f'    if ({f_ds}({code}) != {want}ULL) {{ fprintf(stderr, "FAIL dist {code}\\n"); return 1; }}')

            # Stored blocks
            c_lines.extend([
                f"    {{ const uint8_t b[] = {{ {_c_bytes(stored_hello)} }}; if ({f_st}(b, {len(stored_hello)}, 0) != {len(stored_hello)}ULL) return 2; }}",
                f"    {{ const uint8_t b[] = {{ {_c_bytes(bytes(stored_bad_nlen))} }}; if ({f_st}(b, {len(stored_bad_nlen)}, 0) != 0ULL) return 3; }}",
                f"    {{ const uint8_t b[] = {{ {_c_bytes(bytes(stored_bad_btype))} }}; if ({f_st}(b, {len(stored_bad_btype)}, 0) != 0ULL) return 4; }}",
                f"    {{ const uint8_t b[] = {{ {_c_bytes(stored_hello[:-1])} }}; if ({f_st}(b, {len(stored_hello) - 1}, 0) != 0ULL) return 5; }}",
            ])

            # LZ77 token streams
            c_lines.extend([
                f"    {{ const uint8_t t[] = {{ {_c_bytes(lz_rle)} }}; if ({f_lz}(t, {len(lz_rle)}, 1000) != 359ULL) return 6; if ({f_lz}(t, {len(lz_rle)}, 300) != 301ULL) return 7; }}",
                f"    {{ const uint8_t t[] = {{ {_c_bytes(lz_bad_dist0)} }}; if ({f_lz}(t, {len(lz_bad_dist0)}, 1000) != 1001ULL) return 8; }}",
                f"    {{ const uint8_t t[] = {{ {_c_bytes(lz_bad_under)} }}; if ({f_lz}(t, {len(lz_bad_under)}, 1000) != 1001ULL) return 9; }}",
                f"    {{ const uint8_t t[] = {{ {_c_bytes(lz_bad_win)} }}; if ({f_lz}(t, {len(lz_bad_win)}, 1000) != 1001ULL) return 10; }}",
                f"    {{ const uint8_t t[] = {{ {_c_bytes(lz_bad_trail)} }}; if ({f_lz}(t, {len(lz_bad_trail)}, 1000) != 1001ULL) return 11; }}",
            ])

            # GZIP headers
            c_lines.extend([
                f"    {{ const uint8_t g[] = {{ {_c_bytes(gz_min)} }}; if ({f_gz}(g, {len(gz_min)}) != 10ULL) return 12; }}",
                f"    {{ const uint8_t g[] = {{ {_c_bytes(bytes(gz_full))} }}; if ({f_gz}(g, {len(gz_full)}) != {gz_full_off}ULL) return 13; }}",
                f"    {{ const uint8_t g[] = {{ {_c_bytes(bytes(gz_bad_res))} }}; if ({f_gz}(g, {len(gz_bad_res)}) != 0ULL) return 14; }}",
                f"    {{ const uint8_t g[] = {{ {_c_bytes(bytes(gz_bad_cstr))} }}; if ({f_gz}(g, {len(gz_bad_cstr)}) != 0ULL) return 15; }}",
                f"    {{ const uint8_t g[] = {{ {_c_bytes(gz_min[:17])} }}; if ({f_gz}(g, 17) != 0ULL) return 16; }}",
            ])

            c_lines.extend([
                "    clock_gettime(CLOCK_MONOTONIC, &t1);",
                "    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;",
                f'    fprintf(stderr, "crc_deflate_native ({host_arch}): 4-way IEEE CRC-32 & Castagnoli CRC-32C + RFC 1951 tables/stored/LZ77 + RFC 1952 GZIP (99 checks) OK in %.3f ms\\n", ms);',
                '    puts("crc_deflate_native: OK");',
                "    return 0;",
                "}",
            ])

            c_path = os.path.join(d, "run_crc_deflate.c")
            exe_path = os.path.join(d, "run_crc_deflate")
            with open(c_path, "w", encoding="utf-8") as cf:
                cf.write("\n".join(c_lines))
            link_objs = [objs[(fn, host_arch)] for fn in ALL_FNS] if IS_LINUX_X86 else []
            subprocess.run(["cc", "-O2", c_path] + link_objs + ["-o", exe_path], check=True)
            r = subprocess.run([exe_path], check=True, capture_output=True, text=True)
            self.assertEqual(r.stdout.strip(), "crc_deflate_native: OK")
            if r.stderr.strip():
                sys.stderr.write(r.stderr)


if __name__ == "__main__":
    unittest.main()
