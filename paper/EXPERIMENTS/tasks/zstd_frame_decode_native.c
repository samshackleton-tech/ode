/* Real-silicon correctness harness for `zstd_frame_decode` (RFC 8878 Zstandard Frame Decoder).
 * Contract ID: iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*zfd_fn)(uint8_t *out, const uint8_t *src, uint64_t sn);
static zfd_fn g_fn = NULL;

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static zfd_fn load_jit(const char *path, size_t entry_off) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0 || entry_off >= (size_t)sz) {
        fprintf(stderr, "load_jit: invalid size=%ld or entry_off=%zu\n", sz, entry_off);
        exit(2);
    }
    if (fseek(f, 0, SEEK_SET) != 0) { perror("fseek"); exit(2); }
    uint8_t *tmp = (uint8_t *)malloc((size_t)sz);
    if (!tmp) { perror("malloc"); exit(2); }
    if (fread(tmp, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
    fclose(f);
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = (((size_t)sz + ps - 1) / ps) * ps;
    if (map_sz < ps) map_sz = ps;
#ifdef __APPLE__
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, (size_t)sz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, (size_t)sz);
#else
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); exit(2); }
    memcpy(mem, tmp, (size_t)sz);
    if (mprotect(mem, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(2); }
#endif
    free(tmp);
    return (zfd_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq(uint8_t *out, const uint8_t *src, uint64_t sn);
#define NATIVE_SYM ode_iuieauv65bc56w73vtmdy7wup2um5p46t2yszzu66z3ivzghmpdq
#endif

static inline uint64_t rotl64(uint64_t x, int b) { return (x << b) | (x >> (64 - b)); }

static inline uint32_t load_le32(const uint8_t *p) {
    return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline uint64_t load_le64(const uint8_t *p) {
    return (uint64_t)load_le32(p) | ((uint64_t)load_le32(p + 4) << 32);
}
static inline void put_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}

static uint32_t ref_xxh64_low32(const uint8_t *buf, size_t n) {
    const uint64_t P1 = 11400714785074694791ULL;
    const uint64_t P2 = 14029467366897019727ULL;
    const uint64_t P3 = 1609587929392839161ULL;
    const uint64_t P4 = 9650029242287828579ULL;
    const uint64_t P5 = 2870177450012600261ULL;
    uint64_t h;
    size_t p = 0;
    if (n >= 32) {
        uint64_t v1 = P1 + P2, v2 = P2, v3 = 0, v4 = 0ULL - P1;
        while (p + 32 <= n) {
            v1 = rotl64(v1 + load_le64(buf + p) * P2, 31) * P1;
            v2 = rotl64(v2 + load_le64(buf + p + 8) * P2, 31) * P1;
            v3 = rotl64(v3 + load_le64(buf + p + 16) * P2, 31) * P1;
            v4 = rotl64(v4 + load_le64(buf + p + 24) * P2, 31) * P1;
            p += 32;
        }
        h = rotl64(v1, 1) + rotl64(v2, 7) + rotl64(v3, 12) + rotl64(v4, 18);
        h = (h ^ (rotl64(v1 * P2, 31) * P1)) * P1 + P4;
        h = (h ^ (rotl64(v2 * P2, 31) * P1)) * P1 + P4;
        h = (h ^ (rotl64(v3 * P2, 31) * P1)) * P1 + P4;
        h = (h ^ (rotl64(v4 * P2, 31) * P1)) * P1 + P4;
    } else {
        h = P5;
    }
    h += (uint64_t)n;
    while (p + 8 <= n) {
        uint64_t k1 = rotl64(load_le64(buf + p) * P2, 31) * P1;
        h = rotl64(h ^ k1, 27) * P1 + P4;
        p += 8;
    }
    if (p + 4 <= n) {
        h = rotl64(h ^ ((uint64_t)load_le32(buf + p) * P1), 23) * P2 + P3;
        p += 4;
    }
    while (p < n) {
        h = rotl64(h ^ ((uint64_t)buf[p] * P5), 11) * P1;
        p++;
    }
    h ^= h >> 33; h *= P2;
    h ^= h >> 29; h *= P3;
    h ^= h >> 32;
    return (uint32_t)h;
}

static uint64_t ref_decode(uint8_t out[256], const uint8_t *src, size_t sn) {
    memset(out, 0, 256);
    size_t p = 0;
    while (p + 8 <= sn) {
        uint32_t m = load_le32(src + p);
        if (m < 0x184D2A50u || m > 0x184D2A5Fu) break;
        uint32_t sz = load_le32(src + p + 4);
        if ((uint64_t)p + 8 + sz > sn) return 257;
        p += 8 + sz;
    }
    if (p + 5 > sn || load_le32(src + p) != 0xFD2FB528u) return 257;
    uint8_t fhd = src[p + 4];
    if ((fhd >> 3) & 1) return 257;
    size_t did_f = fhd & 3;
    size_t did_sz = (did_f == 0) ? 0 : (did_f == 1) ? 1 : (did_f == 2) ? 2 : 4;
    size_t chk = (fhd >> 2) & 1;
    size_t ss = (fhd >> 5) & 1;
    size_t fcs_f = fhd >> 6;
    size_t fcs_sz = (fcs_f == 0) ? ss : (fcs_f == 1) ? 2 : (fcs_f == 2) ? 4 : 8;
    size_t p_did = p + 5 + (1 - ss);
    size_t p_fcs = p_did + did_sz;
    size_t p_blk = p_fcs + fcs_sz;
    if (p_blk > sn) return 257;
    for (size_t k = 0; k < did_sz; k++) {
        if (src[p_did + k] != 0) return 257;
    }
    uint64_t fcs_val = 0;
    if (fcs_sz == 1) fcs_val = src[p_fcs];
    else if (fcs_sz == 2) fcs_val = (uint64_t)src[p_fcs] + ((uint64_t)src[p_fcs + 1] << 8) + 256;
    else if (fcs_sz == 4) fcs_val = load_le32(src + p_fcs);
    else if (fcs_sz == 8) fcs_val = load_le64(src + p_fcs);

    uint8_t tmp[256];
    memset(tmp, 0, 256);
    size_t bp = p_blk, op = 0;
    for (;;) {
        if (bp + 3 > sn) return 257;
        uint32_t bh = (uint32_t)src[bp] | ((uint32_t)src[bp + 1] << 8) | ((uint32_t)src[bp + 2] << 16);
        uint32_t last = bh & 1;
        uint32_t bt = (bh >> 1) & 3;
        uint32_t bsz = bh >> 3;
        if (bt == 0) {
            if (bp + 3 + bsz > sn || op + bsz > 256) return 257;
            memcpy(tmp + op, src + bp + 3, bsz);
            bp += 3 + bsz;
            op += bsz;
        } else if (bt == 1) {
            if (bp + 4 > sn || op + bsz > 256) return 257;
            memset(tmp + op, src[bp + 3], bsz);
            bp += 4;
            op += bsz;
        } else {
            return 257;
        }
        if (last) break;
    }
    if (bp + chk * 4 != sn) return 257;
    if (fcs_sz > 0 && fcs_val != op) return 257;
    if (chk && ref_xxh64_low32(tmp, op) != load_le32(src + bp)) return 257;
    memcpy(out, tmp, 256);
    return (uint64_t)op;
}

static int g_pass = 0, g_fail = 0;

static void check_case(const char *tag, const uint8_t *src, size_t sn, uint64_t expect_ret_or_any) {
    uint8_t want_out[256], got_out[256];
    uint64_t want_ret = ref_decode(want_out, src, sn);
    if (expect_ret_or_any != 9999 && want_ret != expect_ret_or_any) {
        fprintf(stderr, "HARNESS_BUG %s: ref_decode=%llu expect=%llu\n",
                tag, (unsigned long long)want_ret, (unsigned long long)expect_ret_or_any);
        g_fail++;
        return;
    }
    memset(got_out, 0xAA, 256);
    uint64_t got_ret = g_fn(got_out, src, (uint64_t)sn);
    if (got_ret != want_ret || memcmp(got_out, want_out, 256) != 0) {
        fprintf(stderr, "FAIL %s (sn=%zu): got_ret=%llu want_ret=%llu\n",
                tag, sn, (unsigned long long)got_ret, (unsigned long long)want_ret);
        for (int i = 0; i < 256; i++) {
            if (got_out[i] != want_out[i]) {
                fprintf(stderr, "  first diff byte %d: got=0x%02x want=0x%02x\n", i, got_out[i], want_out[i]);
                break;
            }
        }
        g_fail++;
    } else {
        g_pass++;
    }
}

static size_t build_raw_frame(uint8_t *dst, const uint8_t *payload, size_t n,
                              int chk, int ss, int fcs_f, int did_f, int unused_bit) {
    size_t p = 0;
    put_le32(dst + p, 0xFD2FB528u); p += 4;
    dst[p++] = (uint8_t)((fcs_f << 6) | (ss << 5) | ((unused_bit & 1) << 4) | ((chk & 1) << 2) | (did_f & 3));
    if (!ss) dst[p++] = 0x20;
    size_t did_sz = (did_f == 0) ? 0 : (did_f == 1) ? 1 : (did_f == 2) ? 2 : 4;
    memset(dst + p, 0, did_sz); p += did_sz;
    size_t fcs_sz = (fcs_f == 0) ? (size_t)ss : (fcs_f == 1) ? 2 : (fcs_f == 2) ? 4 : 8;
    if (fcs_sz == 1) dst[p++] = (uint8_t)n;
    else if (fcs_sz == 2) { uint16_t v = (uint16_t)(n - 256); dst[p++] = (uint8_t)v; dst[p++] = (uint8_t)(v >> 8); }
    else if (fcs_sz == 4) { put_le32(dst + p, (uint32_t)n); p += 4; }
    else if (fcs_sz == 8) { put_le32(dst + p, (uint32_t)n); put_le32(dst + p + 4, 0); p += 8; }
    uint32_t bh = 1u | (0u << 1) | ((uint32_t)n << 3);
    dst[p++] = (uint8_t)bh; dst[p++] = (uint8_t)(bh >> 8); dst[p++] = (uint8_t)(bh >> 16);
    if (n) memcpy(dst + p, payload, n);
    p += n;
    if (chk) { put_le32(dst + p, ref_xxh64_low32(payload, n)); p += 4; }
    return p;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 3) { fprintf(stderr, "usage: %s BIN ENTRY_OFF\n", argv[0]); return 2; }
    g_fn = load_jit(argv[1], (size_t)strtoull(argv[2], NULL, 0));
#else
    (void)argc; (void)argv;
    g_fn = NATIVE_SYM;
#endif
    uint8_t fr[256], pay[256];
    for (int i = 0; i < 256; i++) pay[i] = (uint8_t)((i * 37 + 13) & 0xFF);

    /* 1. Single-block raw frames across key XXH64 stripe/tail boundaries (0,1,3,4,7,8,26,31,32,33,63,64,128,240) */
    const size_t lens[] = { 0, 1, 3, 4, 7, 8, 26, 31, 32, 33, 63, 64, 128, 240 };
    for (size_t i = 0; i < sizeof(lens) / sizeof(lens[0]); i++) {
        size_t n = lens[i];
        size_t sn0 = build_raw_frame(fr, pay, n, 0, 1, 0, 0, 0);
        check_case("raw_nochk", fr, sn0, n);
        size_t sn1 = build_raw_frame(fr, pay, n, 1, 1, 0, 0, 1);
        check_case("raw_chk", fr, sn1, n);
    }

    /* 2. Window descriptor (ss=0), 4B & 8B FCS, 1/2/4B zero DID */
    check_case("win_no_fcs", fr, build_raw_frame(fr, pay, 19, 1, 0, 0, 0, 0), 19);
    check_case("fcs4_did1", fr, build_raw_frame(fr, pay, 45, 1, 1, 2, 1, 0), 45);
    check_case("fcs8_did2", fr, build_raw_frame(fr, pay, 77, 1, 0, 3, 2, 0), 77);
    check_case("did4_zero", fr, build_raw_frame(fr, pay, 12, 0, 1, 0, 3, 0), 12);

    /* 3. Single-block RLE 256 B with 2-byte FCS (raw u16=0 -> 0+256=256!) + XXH64 */
    {
        uint8_t q256[256];
        memset(q256, 'Q', 256);
        size_t p = 0;
        put_le32(fr + p, 0xFD2FB528u); p += 4;
        fr[p++] = (1u << 6) | (1u << 5) | (1u << 2); /* fcs_f=1 (2B), ss=1, chk=1 */
        fr[p++] = 0; fr[p++] = 0; /* 0 + 256 = 256 */
        uint32_t bh = 1u | (1u << 1) | (256u << 3);
        fr[p++] = (uint8_t)bh; fr[p++] = (uint8_t)(bh >> 8); fr[p++] = (uint8_t)(bh >> 16);
        fr[p++] = 'Q';
        put_le32(fr + p, ref_xxh64_low32(q256, 256)); p += 4;
        check_case("rle_256_fcs2_chk", fr, p, 256);
    }

    /* 4. Chained skippable frames (0x184D2A50 & 0x184D2A5F) + multi-block RLE + empty Raw + Raw + RLE + XXH64 */
    {
        uint8_t exp[64];
        memset(exp, 'A', 10);
        memcpy(exp + 10, "HelloZstd!", 10);
        memset(exp + 20, 0x5A, 15);
        size_t p = 0;
        put_le32(fr + p, 0x184D2A50u); p += 4; put_le32(fr + p, 3); p += 4;
        fr[p++] = 1; fr[p++] = 2; fr[p++] = 3;
        put_le32(fr + p, 0x184D2A5Fu); p += 4; put_le32(fr + p, 0); p += 4;
        put_le32(fr + p, 0xFD2FB528u); p += 4;
        fr[p++] = (1u << 5) | (1u << 2); /* ss=1, fcs=1B, chk=1 */
        fr[p++] = 35;
        /* blk1: RLE 'A' x 10 (last=0) */
        uint32_t b1 = 0u | (1u << 1) | (10u << 3);
        fr[p++] = (uint8_t)b1; fr[p++] = (uint8_t)(b1 >> 8); fr[p++] = (uint8_t)(b1 >> 16); fr[p++] = 'A';
        /* blk2: Raw 0 bytes (last=0) */
        uint32_t b2 = 0u;
        fr[p++] = (uint8_t)b2; fr[p++] = (uint8_t)(b2 >> 8); fr[p++] = (uint8_t)(b2 >> 16);
        /* blk3: Raw 10 bytes (last=0) */
        uint32_t b3 = 0u | (0u << 1) | (10u << 3);
        fr[p++] = (uint8_t)b3; fr[p++] = (uint8_t)(b3 >> 8); fr[p++] = (uint8_t)(b3 >> 16);
        memcpy(fr + p, "HelloZstd!", 10); p += 10;
        /* blk4: RLE 0x5A x 15 (last=1) */
        uint32_t b4 = 1u | (1u << 1) | (15u << 3);
        fr[p++] = (uint8_t)b4; fr[p++] = (uint8_t)(b4 >> 8); fr[p++] = (uint8_t)(b4 >> 16); fr[p++] = 0x5A;
        put_le32(fr + p, ref_xxh64_low32(exp, 35)); p += 4;
        check_case("skip2_multiblk_chk", fr, p, 35);
    }

    /* 5. Adversarial malformed frames (ALL must return 257 and zero all 256 output bytes!) */
    check_case("err_empty", fr, 0, 257);
    { uint8_t b3[3] = {0x28, 0xB5, 0x2F}; check_case("err_trunc_magic", b3, 3, 257); }
    { uint8_t badm[8] = {0x29, 0xB5, 0x2F, 0xFD, 0x20, 0x00, 0x01, 0x00}; check_case("err_bad_magic", badm, 8, 257); }
    { uint8_t tsk[10]; put_le32(tsk, 0x184D2A53u); put_le32(tsk + 4, 9); check_case("err_trunc_skip", tsk, 10, 257); }
    { uint8_t osk[8]; put_le32(osk, 0x184D2A53u); put_le32(osk + 4, 0); check_case("err_only_skip", osk, 8, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 0, 1, 0, 0, 0); fr[4] |= 0x08; check_case("err_res_bit", fr, sn, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 0, 1, 0, 1, 0); fr[5] = 1; check_case("err_nonzero_did1", fr, sn, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 0, 1, 0, 3, 0); fr[8] = 1; check_case("err_nonzero_did4", fr, sn, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 0, 1, 0, 0, 0); fr[5] = 6; check_case("err_fcs_mismatch", fr, sn, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 1, 1, 0, 0, 0); fr[sn - 1] ^= 1; check_case("err_bad_chk", fr, sn, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 1, 1, 0, 0, 0); check_case("err_trunc_chk", fr, sn - 1, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 0, 1, 0, 0, 0); fr[sn] = 0; check_case("err_trailing_byte", fr, sn + 1, 257); }
    { size_t sn = build_raw_frame(fr, pay, 5, 0, 1, 0, 0, 0); check_case("err_trunc_raw", fr, sn - 1, 257); }
    { /* Compressed block (type 2) rejected */
      size_t p = 0; put_le32(fr, 0xFD2FB528u); p = 4; fr[p++] = 0x20; fr[p++] = 1;
      uint32_t bh = 1u | (2u << 1) | (1u << 3);
      fr[p++] = (uint8_t)bh; fr[p++] = (uint8_t)(bh >> 8); fr[p++] = (uint8_t)(bh >> 16); fr[p++] = 0;
      check_case("err_type2_comp", fr, p, 257);
    }
    { /* Reserved block (type 3) rejected */
      size_t p = 0; put_le32(fr, 0xFD2FB528u); p = 4; fr[p++] = 0x20; fr[p++] = 0;
      uint32_t bh = 1u | (3u << 1) | (0u << 3);
      fr[p++] = (uint8_t)bh; fr[p++] = (uint8_t)(bh >> 8); fr[p++] = (uint8_t)(bh >> 16);
      check_case("err_type3_res", fr, p, 257);
    }
    { /* RLE overflow > 256 B rejected */
      size_t p = 0; put_le32(fr, 0xFD2FB528u); p = 4; fr[p++] = 0x00; fr[p++] = 0x00; /* ss=0, no fcs */
      uint32_t bh = 1u | (1u << 1) | (257u << 3);
      fr[p++] = (uint8_t)bh; fr[p++] = (uint8_t)(bh >> 8); fr[p++] = (uint8_t)(bh >> 16); fr[p++] = 'X';
      check_case("err_rle_overflow", fr, p, 257);
    }

    if (g_fail) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", g_fail, g_pass + g_fail);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", g_pass, g_pass);
    return 0;
}
