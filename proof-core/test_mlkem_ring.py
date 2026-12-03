#!/usr/bin/env python3
"""End-to-end dual-verification & real-silicon FIPS 203 ML-KEM polynomial ring tests.

1. Canonicalizes all four exported functions (`mlkem_ntt`, `mlkem_basemul`,
   `mlkem_intt`, `mlkem_poly_mul`) in `mlkem_ntt_reference.ode` on BOTH x86-64
   and AArch64, and checks that `mlkem_ntt.json`'s `contract_header` yields
   the exact same nameless contract ID on both targets.
2. Compiles and dual-verifies (`odeverify` + `ode-verify2` = `shown`) all four
   functions on the host target.
3. Executes `mlkem_ntt_native.c` (`NATIVE_PASS 30/30`, plus `-Wall -Wextra
   -fsanitize=undefined -fno-sanitize-recover=all` on x86-64 Linux).
4. Executes all four verified native objects together on real silicon with guard
   canaries and input snapshots to test:
   - standalone `mlkem_basemul` against an independent FIPS 203 Alg. 11-12 oracle
     (including non-canonical 12-bit inputs 3328, 3329, 3330, 4095 in both nibble lanes),
   - standalone `mlkem_intt` against an independent FIPS 203 Alg. 10 butterfly oracle
     (including non-canonical 12-bit inputs in both nibble lanes),
   - round-trip `mlkem_intt(mlkem_ntt(a)) == canonical(a)`, and
   - the FIPS 203 NTT Convolution Theorem across 24 polynomial pairs:
     `mlkem_intt(mlkem_basemul(mlkem_ntt(a), mlkem_ntt(b))) == mlkem_poly_mul(a, b)
      == (a(X) * b(X)) mod (X^256 + 1, 3329)`.
"""
import json
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for _d in ("lang", "core", "kcheck", "proof-core", "paper/EXPERIMENTS"):
    _p = str(ROOT / _d)
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ode_canon
import run_suite

SPEC_DIR = str(ROOT / "paper" / "EXPERIMENTS" / "tasks")
STD_DIR = str(ROOT / "std")
REF_ODE = str(ROOT / "paper" / "EXPERIMENTS" / "tasks" / "mlkem_ntt_reference.ode")
TASK_JSON = ROOT / "paper" / "EXPERIMENTS" / "tasks" / "mlkem_ntt.json"
NATIVE_C = str(ROOT / "paper" / "EXPERIMENTS" / "tasks" / "mlkem_ntt_native.c")

EXPECTED_IDS = {
    "mlkem_ntt": "heejsulqxiddsreh35ioqc47u57qjhd7xtxpoapjwczzf3cgr52q",
    "mlkem_basemul": "z6gcalsiykh4xkl3l2sk25w324rd6vk2w2ubog7nyswrveacbxsq",
    "mlkem_intt": "7aagt4coipwuc3wawevy6j62jbr734aqek6s6ys3wzu6ksoqduua",
    "mlkem_poly_mul": "ekqgsdalzr34kswkrd5yurxeegsrqlunjpz66rirxhnspbh5nija",
}


def _host_target():
    m = platform.machine().lower()
    if m in ("x86_64", "amd64"):
        return "x86_64"
    if m in ("arm64", "aarch64"):
        return "arm64"
    raise unittest.SkipTest(f"host arch {m!r} not in (x86_64, arm64)")


def _extract_relocated_arm64_text(obj_path: Path, sym_name: str):
    """Extract and validate .text from an ELF64 arm64 .o with internal JUMP26/CALL26 resolved."""
    data = obj_path.read_bytes()
    if len(data) < 64 or data[:6] != b"\x7fELF\x02\x01":
        raise ValueError(f"{obj_path}: not a little-endian ELF64 object")
    e_type, e_machine = struct.unpack_from("<HH", data, 16)
    if e_type != 1 or e_machine != 183:
        raise ValueError(f"{obj_path}: expected ET_REL EM_AARCH64, got type={e_type} machine={e_machine}")
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    if e_shentsize != 64 or e_shnum == 0 or e_shstrndx >= e_shnum:
        raise ValueError(f"{obj_path}: malformed section header table")
    if e_shoff + e_shnum * e_shentsize > len(data):
        raise ValueError(f"{obj_path}: section header table exceeds file")
    shdrs = [
        struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize)
        for i in range(e_shnum)
    ]
    shstr_off, shstr_sz = shdrs[e_shstrndx][4], shdrs[e_shstrndx][5]
    if shstr_off + shstr_sz > len(data):
        raise ValueError(f"{obj_path}: .shstrtab out of bounds")

    def _cstr(buf_off, buf_sz, idx):
        if idx >= buf_sz:
            raise ValueError(f"{obj_path}: string index out of bounds")
        end = data.index(b"\x00", buf_off + idx, buf_off + buf_sz)
        return data[buf_off + idx : end].decode("ascii")

    text_idx = symtab_idx = strtab_idx = None
    rela_idxs = []
    for i, sh in enumerate(shdrs):
        nm = _cstr(shstr_off, shstr_sz, sh[0])
        if sh[1] != 8 and sh[4] + sh[5] > len(data):
            raise ValueError(f"{obj_path}: section {nm} out of bounds")
        if nm == ".text":
            if text_idx is not None:
                raise ValueError(f"{obj_path}: duplicate .text section")
            text_idx = i
        elif sh[1] == 2:
            if symtab_idx is not None:
                raise ValueError(f"{obj_path}: duplicate SHT_SYMTAB")
            symtab_idx = i
            strtab_idx = sh[6]
    if text_idx is None or symtab_idx is None or strtab_idx >= e_shnum:
        raise ValueError(f"{obj_path}: missing .text / symtab / strtab")
    for i, sh in enumerate(shdrs):
        if sh[1] == 9 and sh[7] == text_idx:
            raise ValueError(f"{obj_path}: SHT_REL targeting .text refused")
        if sh[1] == 4 and sh[7] == text_idx:
            if sh[6] != symtab_idx or sh[5] % 24 != 0:
                raise ValueError(f"{obj_path}: malformed .rela.text")
            rela_idxs.append(i)

    t_off, t_sz = shdrs[text_idx][4], shdrs[text_idx][5]
    if t_sz == 0 or (t_sz & 3) != 0:
        raise ValueError(f"{obj_path}: .text size {t_sz} invalid for arm64")
    code = bytearray(data[t_off : t_off + t_sz])

    s_off, s_sz = shdrs[symtab_idx][4], shdrs[symtab_idx][5]
    str_off, str_sz = shdrs[strtab_idx][4], shdrs[strtab_idx][5]
    if s_sz % 24 != 0:
        raise ValueError(f"{obj_path}: malformed symtab size")
    syms = []
    entry_off = None
    for off in range(s_off, s_off + s_sz, 24):
        st_name, st_info, _st_other, st_shndx, st_val, st_size = struct.unpack_from("<IBBHQQ", data, off)
        nm = _cstr(str_off, str_sz, st_name)
        st_type = st_info & 0xF
        syms.append((nm, st_type, st_shndx, st_val, st_size))
        if nm == sym_name:
            if st_type != 2 or st_shndx != text_idx or st_size == 0 or st_val + st_size > t_sz or (st_val & 3) != 0:
                raise ValueError(f"{obj_path}: invalid entry symbol {sym_name}")
            if entry_off is not None:
                raise ValueError(f"{obj_path}: duplicate entry symbol {sym_name}")
            entry_off = st_val
    if entry_off is None:
        raise ValueError(f"{obj_path}: symbol {sym_name} missing")

    seen_sites = set()
    for ridx in rela_idxs:
        r_off, r_sz = shdrs[ridx][4], shdrs[ridx][5]
        for off in range(r_off, r_off + r_sz, 24):
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, off)
            r_sym = r_info >> 32
            r_type = r_info & 0xFFFFFFFF
            if r_type not in (282, 283):
                raise ValueError(f"{obj_path}: unexpected arm64 reloc type {r_type}")
            if r_offset in seen_sites or (r_offset & 3) != 0 or r_offset + 4 > t_sz:
                raise ValueError(f"{obj_path}: invalid/duplicate reloc site {r_offset}")
            seen_sites.add(r_offset)
            if r_sym >= len(syms):
                raise ValueError(f"{obj_path}: reloc symbol index out of bounds")
            _nm, _ty, shndx, sval, _ssz = syms[r_sym]
            target_addr = sval + r_addend
            if shndx != text_idx or target_addr < 0 or target_addr >= t_sz or (target_addr & 3) != 0:
                raise ValueError(f"{obj_path}: reloc target out of .text")
            word = struct.unpack_from("<I", code, r_offset)[0]
            op6 = word >> 26
            want_op6 = 0x05 if r_type == 282 else 0x25
            if op6 != want_op6:
                raise ValueError(f"{obj_path}: reloc opcode mismatch at {r_offset}: {op6:#x} != {want_op6:#x}")
            disp = target_addr - r_offset
            imm_signed = disp >> 2
            if imm_signed < -(1 << 25) or imm_signed >= (1 << 25):
                raise ValueError(f"{obj_path}: arm64 branch displacement out of 26-bit signed range")
            word = (word & 0xFC000000) | (imm_signed & 0x03FFFFFF)
            struct.pack_into("<I", code, r_offset, word)

    return bytes(code), entry_off


RING_HARNESS_C = r"""
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*fn1_t)(uint8_t *out, const uint8_t *a, uint64_t an);
typedef void (*fn2_t)(uint8_t *out, const uint8_t *a, uint64_t an,
                      const uint8_t *b, uint64_t bn);

#ifdef RING_JIT
#include <sys/mman.h>
#if defined(__APPLE__) && defined(__aarch64__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif

static uint64_t parse_entry_off(const char *s, size_t max_sz) {
    if (!s || s[0] < '0' || s[0] > '9') { exit(2); }
    for (const char *p = s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') { exit(2); }
    }
    char *end = NULL;
    errno = 0;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || end == s || *end != '\0' || v >= (unsigned long long)max_sz) { exit(2); }
#if defined(__aarch64__)
    if ((v & 3ULL) != 0 || max_sz < 4 || v > (unsigned long long)(max_sz - 4)) { exit(2); }
#endif
    return (uint64_t)v;
}

static void *load_fn(const char *path, const char *off_s) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); fclose(f); exit(2); }
    long sz = ftell(f);
    if (sz <= 0 || sz > 16 * 1024 * 1024) { fclose(f); exit(2); }
    rewind(f);
    size_t bsz = (size_t)sz;
    uint64_t off = parse_entry_off(off_s, bsz);
    uint8_t *tmp = (uint8_t *)malloc(bsz);
    if (!tmp || fread(tmp, 1, bsz, f) != bsz) { free(tmp); fclose(f); exit(2); }
    fclose(f);
    size_t psz = (bsz + 4095u) & ~4095u;
#if defined(__APPLE__) && defined(__aarch64__)
    if (!pthread_jit_write_protect_supported_np()) { free(tmp); exit(2); }
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { free(tmp); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, bsz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, psz);
#else
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (mem == MAP_FAILED) { free(tmp); exit(2); }
    memcpy(mem, tmp, bsz);
    if (mprotect(mem, psz, PROT_READ | PROT_EXEC) != 0) { free(tmp); exit(2); }
#if defined(__GNUC__) || defined(__clang__)
    __builtin___clear_cache((char *)mem, (char *)mem + bsz);
#endif
#endif
    free(tmp);
    return (uint8_t *)mem + (size_t)off;
}
#else
extern void ode_heejsulqxiddsreh35ioqc47u57qjhd7xtxpoapjwczzf3cgr52q(uint8_t *, const uint8_t *, uint64_t);
extern void ode_z6gcalsiykh4xkl3l2sk25w324rd6vk2w2ubog7nyswrveacbxsq(uint8_t *, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
extern void ode_7aagt4coipwuc3wawevy6j62jbr734aqek6s6ys3wzu6ksoqduua(uint8_t *, const uint8_t *, uint64_t);
extern void ode_ekqgsdalzr34kswkrd5yurxeegsrqlunjpz66rirxhnspbh5nija(uint8_t *, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
#endif

#define Q 3329u

static uint32_t bitrev7(uint32_t x) {
    uint32_t r = 0;
    for (int i = 0; i < 7; i++) { r = (r << 1) | (x & 1u); x >>= 1; }
    return r;
}

static uint32_t pow_zeta(uint32_t e) {
    uint32_t res = 1u, base = 17u;
    for (int i = 0; i < 8; i++) {
        if (e & 1u) res = (res * base) % Q;
        base = (base * base) % Q;
        e >>= 1;
    }
    return res;
}

static void dec12(uint16_t f[256], const uint8_t b[384]) {
    for (size_t i = 0; i < 128; i++) {
        uint32_t b0 = b[3 * i], b1 = b[3 * i + 1], b2 = b[3 * i + 2];
        f[2 * i] = (uint16_t)((b0 | ((b1 & 0x0Fu) << 8)) % Q);
        f[2 * i + 1] = (uint16_t)(((b1 >> 4) | (b2 << 4)) % Q);
    }
}

static void enc12(uint8_t b[384], const uint16_t f[256]) {
    for (size_t i = 0; i < 128; i++) {
        uint32_t c0 = f[2 * i], c1 = f[2 * i + 1];
        b[3 * i] = (uint8_t)(c0 & 0xFFu);
        b[3 * i + 1] = (uint8_t)(((c0 >> 8) & 0x0Fu) | ((c1 & 0x0Fu) << 4));
        b[3 * i + 2] = (uint8_t)((c1 >> 4) & 0xFFu);
    }
}

/* Independent FIPS 203 Algorithms 11-12 (MultiplyNTTs) reference oracle. */
static void basemul_ref(uint8_t out[384], const uint8_t fa_b[384], const uint8_t fb_b[384]) {
    uint16_t fa[256], fb[256], h[256];
    dec12(fa, fa_b);
    dec12(fb, fb_b);
    for (size_t i = 0; i < 128; i++) {
        uint32_t g = pow_zeta(2u * bitrev7((uint32_t)i) + 1u);
        uint32_t a0 = fa[2 * i], a1 = fa[2 * i + 1];
        uint32_t b0 = fb[2 * i], b1 = fb[2 * i + 1];
        uint32_t p1 = (a1 * b1) % Q;
        h[2 * i] = (uint16_t)(((a0 * b0) % Q + (p1 * g) % Q) % Q);
        h[2 * i + 1] = (uint16_t)(((a0 * b1) % Q + (a1 * b0) % Q) % Q);
    }
    enc12(out, h);
}

/* Independent FIPS 203 Algorithm 10 (Gentleman-Sande butterfly NTT^-1) oracle. */
static void intt_alg10_ref(uint8_t out[384], const uint8_t fh_b[384]) {
    uint16_t f[256];
    dec12(f, fh_b);
    uint32_t k = 127u;
    for (size_t len = 2; len <= 128; len <<= 1) {
        for (size_t start = 0; start < 256; start += 2 * len) {
            uint32_t z = pow_zeta(bitrev7(k--));
            for (size_t j = start; j < start + len; j++) {
                uint32_t t = f[j];
                uint32_t v = f[j + len];
                f[j] = (uint16_t)((t + v) % Q);
                f[j + len] = (uint16_t)((z * ((v + Q - t) % Q)) % Q);
            }
        }
    }
    for (size_t i = 0; i < 256; i++) {
        f[i] = (uint16_t)(((uint32_t)f[i] * 3303u) % Q);
    }
    enc12(out, f);
}

static void schoolbook_mul(uint8_t out[384], const uint8_t a_b[384], const uint8_t b_b[384]) {
    uint16_t a[256], b[256], c[256];
    dec12(a, a_b);
    dec12(b, b_b);
    memset(c, 0, sizeof(c));
    for (size_t i = 0; i < 256; i++) {
        for (size_t j = 0; j < 256; j++) {
            uint32_t p = ((uint32_t)a[i] * (uint32_t)b[j]) % Q;
            if (i + j < 256) {
                c[i + j] = (uint16_t)((c[i + j] + p) % Q);
            } else {
                c[i + j - 256] = (uint16_t)((c[i + j - 256] + Q - p) % Q);
            }
        }
    }
    enc12(out, c);
}

static int call_fn1_guarded(fn1_t fn, const char *tag, uint8_t out[384], const uint8_t in[384]) {
    uint8_t in_g[64 + 384 + 64], out_g[64 + 384 + 64];
    memset(in_g, 0x5Au, sizeof(in_g));
    memcpy(in_g + 64, in, 384);
    memset(out_g, 0xA5u, sizeof(out_g));
    fn(out_g + 64, in_g + 64, 384u);
    for (size_t i = 0; i < 64; i++) {
        if (out_g[i] != 0xA5u || out_g[64 + 384 + i] != 0xA5u ||
            in_g[i] != 0x5Au || in_g[64 + 384 + i] != 0x5Au) {
            fprintf(stderr, "RING_FAIL %s: canary clobbered\n", tag);
            return 0;
        }
    }
    if (memcmp(in_g + 64, in, 384) != 0) {
        fprintf(stderr, "RING_FAIL %s: input mutated\n", tag);
        return 0;
    }
    memcpy(out, out_g + 64, 384);
    return 1;
}

static int call_fn2_guarded(fn2_t fn, const char *tag, uint8_t out[384],
                            const uint8_t a[384], const uint8_t b[384], int alias_ab) {
    uint8_t a_g[64 + 384 + 64], b_g[64 + 384 + 64], out_g[64 + 384 + 64];
    memset(a_g, 0x5Au, sizeof(a_g));
    memcpy(a_g + 64, a, 384);
    memset(b_g, 0x3Cu, sizeof(b_g));
    memcpy(b_g + 64, b, 384);
    memset(out_g, 0xA5u, sizeof(out_g));
    if (alias_ab) {
        fn(out_g + 64, a_g + 64, 384u, a_g + 64, 384u);
    } else {
        fn(out_g + 64, a_g + 64, 384u, b_g + 64, 384u);
    }
    for (size_t i = 0; i < 64; i++) {
        if (out_g[i] != 0xA5u || out_g[64 + 384 + i] != 0xA5u ||
            a_g[i] != 0x5Au || a_g[64 + 384 + i] != 0x5Au ||
            b_g[i] != 0x3Cu || b_g[64 + 384 + i] != 0x3Cu) {
            fprintf(stderr, "RING_FAIL %s: canary clobbered\n", tag);
            return 0;
        }
    }
    if (memcmp(a_g + 64, a, 384) != 0 || (!alias_ab && memcmp(b_g + 64, b, 384) != 0)) {
        fprintf(stderr, "RING_FAIL %s: input mutated\n", tag);
        return 0;
    }
    memcpy(out, out_g + 64, 384);
    return 1;
}

static uint64_t lcg(uint64_t *st) {
    *st = (*st * 6364136223846793005ULL) + 1442695040888963407ULL;
    return *st;
}

static int check_pair(fn1_t ntt, fn2_t basemul, fn1_t intt, fn2_t polymul,
                      const char *name, const uint8_t a[384], const uint8_t b[384],
                      const uint8_t *want_opt, int alias_ab) {
    uint8_t a_canon[384], na[384], nb[384], rt_a[384], bm[384], prod_ntt[384], prod_dir[384], ref[384];
    uint16_t tmp[256];
    /* Pre-compute independent oracle results before any tested call. */
    dec12(tmp, a);
    enc12(a_canon, tmp);
    schoolbook_mul(ref, a, alias_ab ? a : b);
    if (want_opt && memcmp(ref, want_opt, 384) != 0) {
        fprintf(stderr, "RING_ORACLE_FAIL %s\n", name);
        return 0;
    }

    if (!call_fn1_guarded(ntt, name, na, a)) return 0;
    if (!call_fn1_guarded(intt, name, rt_a, na)) return 0;
    if (memcmp(rt_a, a_canon, 384) != 0) {
        fprintf(stderr, "RING_FAIL %s: INTT(NTT(a)) != a mod 3329\n", name);
        return 0;
    }

    if (alias_ab) {
        if (!call_fn2_guarded(basemul, name, bm, na, na, 1)) return 0;
        if (!call_fn1_guarded(intt, name, prod_ntt, bm)) return 0;
        if (!call_fn2_guarded(polymul, name, prod_dir, a, a, 1)) return 0;
    } else {
        if (!call_fn1_guarded(ntt, name, nb, b)) return 0;
        if (!call_fn2_guarded(basemul, name, bm, na, nb, 0)) return 0;
        if (!call_fn1_guarded(intt, name, prod_ntt, bm)) return 0;
        if (!call_fn2_guarded(polymul, name, prod_dir, a, b, 0)) return 0;
    }

    if (memcmp(prod_ntt, ref, 384) != 0) {
        fprintf(stderr, "RING_FAIL %s: INTT(BaseMul(NTT(a), NTT(b))) != schoolbook\n", name);
        return 0;
    }
    if (memcmp(prod_dir, ref, 384) != 0) {
        fprintf(stderr, "RING_FAIL %s: mlkem_poly_mul != schoolbook\n", name);
        return 0;
    }
    return 1;
}

static void pack_raw_12bit(uint8_t out[384], const uint16_t raw[256]) {
    for (size_t i = 0; i < 128; i++) {
        uint32_t c0 = raw[2 * i] & 0xFFFu;
        uint32_t c1 = raw[2 * i + 1] & 0xFFFu;
        out[3 * i] = (uint8_t)(c0 & 0xFFu);
        out[3 * i + 1] = (uint8_t)(((c0 >> 8) & 0x0Fu) | ((c1 & 0x0Fu) << 4));
        out[3 * i + 2] = (uint8_t)((c1 >> 4) & 0xFFu);
    }
}

int main(int argc, char **argv) {
#ifdef RING_JIT
    if (argc != 9) { fprintf(stderr, "need 4 (bin, off) pairs\n"); return 2; }
    fn1_t ntt = (fn1_t)load_fn(argv[1], argv[2]);
    fn2_t basemul = (fn2_t)load_fn(argv[3], argv[4]);
    fn1_t intt = (fn1_t)load_fn(argv[5], argv[6]);
    fn2_t polymul = (fn2_t)load_fn(argv[7], argv[8]);
#else
    (void)argc; (void)argv;
    fn1_t ntt = ode_heejsulqxiddsreh35ioqc47u57qjhd7xtxpoapjwczzf3cgr52q;
    fn2_t basemul = ode_z6gcalsiykh4xkl3l2sk25w324rd6vk2w2ubog7nyswrveacbxsq;
    fn1_t intt = ode_7aagt4coipwuc3wawevy6j62jbr734aqek6s6ys3wzu6ksoqduua;
    fn2_t polymul = ode_ekqgsdalzr34kswkrd5yurxeegsrqlunjpz66rirxhnspbh5nija;
#endif
    int pass = 0, total = 0;
    uint16_t pa[256], pb[256], pw[256];
    uint8_t a[384], b[384], w[384], got[384], ref[384];

    /* 1. X * X^255 == -1 == 3328 mod (X^256 + 1, 3329) */
    memset(pa, 0, sizeof(pa)); pa[1] = 1;
    memset(pb, 0, sizeof(pb)); pb[255] = 1;
    memset(pw, 0, sizeof(pw)); pw[0] = 3328;
    enc12(a, pa); enc12(b, pb); enc12(w, pw);
    total++; pass += check_pair(ntt, basemul, intt, polymul, "negacyclic_X_X255", a, b, w, 0);

    /* 2. Identity: a * 1 == a */
    uint64_t rng = 0x51A0F1B5203ULL;
    for (size_t i = 0; i < 256; i++) pa[i] = (uint16_t)((lcg(&rng) >> 32) % Q);
    memset(pb, 0, sizeof(pb)); pb[0] = 1;
    enc12(a, pa); enc12(b, pb);
    total++; pass += check_pair(ntt, basemul, intt, polymul, "identity_1", a, b, a, 0);

    /* 3. Zero: a * 0 == 0 */
    memset(b, 0, sizeof(b)); memset(w, 0, sizeof(w));
    total++; pass += check_pair(ntt, basemul, intt, polymul, "zero", a, b, w, 0);

    /* 4. Max canonical (q-1) * (q-1) */
    for (size_t i = 0; i < 256; i++) { pa[i] = 3328; pb[i] = 3328; }
    enc12(a, pa); enc12(b, pb);
    total++; pass += check_pair(ntt, basemul, intt, polymul, "all_3328", a, b, NULL, 0);

    /* 5. Non-canonical 0xFF bytes (4095 % 3329 == 766) */
    memset(a, 0xFF, sizeof(a)); memset(b, 0xFF, sizeof(b));
    total++; pass += check_pair(ntt, basemul, intt, polymul, "all_0xFF", a, b, NULL, 0);

    /* 6. Aliased squaring (a == b pointer) */
    for (size_t i = 0; i < 256; i++) pa[i] = (uint16_t)((lcg(&rng) >> 32) % Q);
    enc12(a, pa);
    total++; pass += check_pair(ntt, basemul, intt, polymul, "aliased_square", a, a, NULL, 1);

    /* 7-24. 18 deterministic PRNG pairs (incl. commutativity swap on odd indices) */
    for (int t = 0; t < 18; t++) {
        char nm[32];
        snprintf(nm, sizeof(nm), "ring_prng_%02d", t);
        if ((t & 1) == 0) {
            for (size_t i = 0; i < 256; i++) {
                pa[i] = (uint16_t)((lcg(&rng) >> 32) % Q);
                pb[i] = (uint16_t)((lcg(&rng) >> 32) % Q);
            }
            enc12(a, pa); enc12(b, pb);
            total++; pass += check_pair(ntt, basemul, intt, polymul, nm, a, b, NULL, 0);
        } else {
            total++; pass += check_pair(ntt, basemul, intt, polymul, nm, b, a, NULL, 0);
        }
    }

    /* 25-26. Standalone packed-domain tests for mlkem_basemul & mlkem_intt with
     * non-canonical 12-bit inputs {3328, 3329, 3330, 4095} in BOTH nibble lanes,
     * including the final pair (indices 254, 255). */
    const uint16_t edge4[4] = { 3328u, 3329u, 3330u, 4095u };
    for (size_t i = 0; i < 256; i++) {
        pa[i] = edge4[i & 3u];
        pb[i] = edge4[(i + 1u) & 3u];
    }
    pa[254] = 4095u; pa[255] = 3329u;
    pb[254] = 3330u; pb[255] = 4095u;
    pack_raw_12bit(a, pa);
    pack_raw_12bit(b, pb);

    total++;
    basemul_ref(ref, a, b);
    if (call_fn2_guarded(basemul, "standalone_basemul_noncanon", got, a, b, 0) &&
        memcmp(got, ref, 384) == 0) {
        pass++;
    } else {
        fprintf(stderr, "RING_FAIL standalone_basemul_noncanon\n");
    }

    total++;
    intt_alg10_ref(ref, a);
    if (call_fn1_guarded(intt, "standalone_intt_noncanon", got, a) &&
        memcmp(got, ref, 384) == 0) {
        pass++;
    } else {
        fprintf(stderr, "RING_FAIL standalone_intt_noncanon\n");
    }

    if (pass != total) {
        fprintf(stderr, "RING_FAIL %d/%d\n", pass, total);
        return 1;
    }
    printf("RING_PASS %d/%d\n", pass, total);
    return 0;
}
"""


class TestMlKemRing(unittest.TestCase):
    def test_1_all_four_contracts_identical_across_targets(self):
        with open(TASK_JSON, encoding="utf-8") as f:
            task = json.load(f)
        ref_text = Path(REF_ODE).read_text(encoding="utf-8")
        stub = task["contract_header"] + "{\n  for i in 0..384 { out[i] := 0 }\n}\n"
        for tgt in ("x86_64", "arm64"):
            res_hdr = ode_canon.canonicalize_ode(
                stub, "mlkem_ntt", target=tgt, stores=(SPEC_DIR, STD_DIR),
            )
            self.assertEqual(res_hdr["contract_id"], EXPECTED_IDS["mlkem_ntt"])
            self.assertEqual(res_hdr["contract_id"], task["expected_contract_id"])
            for fn_name, exp_cid in EXPECTED_IDS.items():
                res_ref = ode_canon.canonicalize_ode(
                    ref_text, fn_name, target=tgt, stores=(SPEC_DIR, STD_DIR),
                )
                self.assertEqual(res_ref["contract_id"], exp_cid, f"{fn_name} ({tgt}) mismatch")

    def test_2_dual_verify_and_real_silicon_convolution_theorem(self):
        tgt = _host_target()
        with tempfile.TemporaryDirectory(prefix="mlkem_ring_") as td:
            td_p = Path(td)
            objs = {}
            for fn_name, exp_cid in EXPECTED_IDS.items():
                obj_p = td_p / f"{fn_name}.o"
                pf_p = td_p / f"{fn_name}.proof"
                r = subprocess.run([
                    sys.executable, str(ROOT / "lang" / "ode_tool.py"), "pack", REF_ODE,
                    "--fn", fn_name, "--target", tgt, "--c-abi",
                    "--store", SPEC_DIR, "--store", STD_DIR,
                    "--out", str(obj_p), "--proof", str(pf_p),
                    "--verifier", "both",
                ], capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, f"pack {fn_name} failed:\n{r.stdout}\n{r.stderr}")
                self.assertIn(exp_cid, r.stdout)
                self.assertIn("odeverify (shown), verify2 (shown)", r.stdout)
                self.assertIn("VERDICT:           shown", r.stdout)
                objs[fn_name] = obj_p

            # Run mlkem_ntt_native.c via run_suite.run_native_test (matches cold-room path)
            with open(TASK_JSON, encoding="utf-8") as f:
                task = json.load(f)
            status_nat, msg_nat = run_suite.run_native_test(
                objs["mlkem_ntt"], task, tgt, None,
            )
            self.assertEqual(status_nat, "pass", f"mlkem_ntt_native failed: {status_nat} {msg_nat}")
            self.assertIn("NATIVE_PASS 30/30", msg_nat)

            # On x86-64 Linux, also check mlkem_ntt_native.c under UBSan
            if tgt == "x86_64" and platform.system() == "Linux":
                ub_bin = td_p / "mlkem_ntt_ubsan"
                rc = subprocess.run([
                    "cc", "-O2", "-Wall", "-Wextra",
                    "-fsanitize=undefined", "-fno-sanitize-recover=all",
                    NATIVE_C, str(objs["mlkem_ntt"]), "-o", str(ub_bin),
                ], capture_output=True, text=True)
                self.assertEqual(rc.returncode, 0, rc.stderr)
                self.assertEqual(rc.stderr.strip(), "", f"compiler warnings:\n{rc.stderr}")
                rr = subprocess.run([str(ub_bin)], capture_output=True, text=True)
                self.assertEqual(rr.returncode, 0, rr.stdout + rr.stderr)
                self.assertIn("NATIVE_PASS 30/30", rr.stdout)

            # Run full 4-object FIPS 203 NTT Convolution Theorem + standalone oracles
            ring_c = td_p / "ring_harness.c"
            ring_c.write_text(RING_HARNESS_C, encoding="utf-8")
            ring_bin = td_p / "ring_bin"
            if tgt == "arm64" and platform.system() == "Darwin":
                rc = subprocess.run([
                    "cc", "-O2", "-Wall", "-Wextra", "-DRING_JIT",
                    str(ring_c), "-o", str(ring_bin),
                ], capture_output=True, text=True)
                self.assertEqual(rc.returncode, 0, rc.stderr)
                args = [str(ring_bin)]
                for fn_name in ("mlkem_ntt", "mlkem_basemul", "mlkem_intt", "mlkem_poly_mul"):
                    code, off = _extract_relocated_arm64_text(
                        objs[fn_name], f"ode_{EXPECTED_IDS[fn_name]}"
                    )
                    bp = td_p / f"{fn_name}.bin"
                    bp.write_bytes(code)
                    args.extend([str(bp), str(off)])
                rr = subprocess.run(args, capture_output=True, text=True)
            else:
                flags = ["-O2", "-Wall", "-Wextra"]
                if platform.system() == "Linux":
                    flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
                rc = subprocess.run(
                    ["cc"] + flags + [
                        str(ring_c),
                        str(objs["mlkem_ntt"]),
                        str(objs["mlkem_basemul"]),
                        str(objs["mlkem_intt"]),
                        str(objs["mlkem_poly_mul"]),
                        "-o", str(ring_bin),
                    ],
                    capture_output=True, text=True,
                )
                self.assertEqual(rc.returncode, 0, rc.stderr)
                self.assertEqual(rc.stderr.strip(), "", f"compiler warnings:\n{rc.stderr}")
                rr = subprocess.run([str(ring_bin)], capture_output=True, text=True)

            self.assertEqual(rr.returncode, 0, rr.stdout + rr.stderr)
            self.assertIn("RING_PASS 26/26", rr.stdout)


if __name__ == "__main__":
    unittest.main()
