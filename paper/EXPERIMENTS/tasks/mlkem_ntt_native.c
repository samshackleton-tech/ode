/* Native execution harness for `mlkem_ntt` (NIST FIPS 203 Algorithm 9).
 *
 * Signature:
 *   void ode_heejsulqxiddsreh35ioqc47u57qjhd7xtxpoapjwczzf3cgr52q(
 *       uint8_t out[384], const uint8_t a[384], uint64_t an);
 *
 * Independent reference oracle: implements the official NIST FIPS 203
 * Algorithm 9 in-place Cooley-Tukey butterfly NTT (completely different
 * algorithm from Ode's Equation 4.9 Horner evaluation) plus FIPS 203
 * Algorithms 5-6 ByteEncode_12 / ByteDecode_12, with zero UB under
 * `-Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all`.
 */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*mlkem_ntt_fn)(uint8_t *out, const uint8_t *a, uint64_t an);

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#if defined(__APPLE__) && defined(__aarch64__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif

static uint64_t parse_entry_off(const char *s, size_t max_sz) {
    if (!s || s[0] < '0' || s[0] > '9') {
        fprintf(stderr, "NATIVE_FAIL invalid entry_off '%s' for %zu B binary\n",
                s ? s : "(null)", max_sz);
        exit(2);
    }
    for (const char *p = s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') {
            fprintf(stderr, "NATIVE_FAIL non-decimal entry_off '%s'\n", s);
            exit(2);
        }
    }
    char *end = NULL;
    errno = 0;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || end == s || *end != '\0' || v >= (unsigned long long)max_sz) {
        fprintf(stderr, "NATIVE_FAIL out-of-range entry_off '%s' for %zu B binary\n", s, max_sz);
        exit(2);
    }
#if defined(__aarch64__)
    if ((v & 3ULL) != 0 || max_sz < 4 || v > (unsigned long long)(max_sz - 4)) {
        fprintf(stderr, "NATIVE_FAIL arm64 entry_off %llu not divisible by 4 or truncated\n", v);
        exit(2);
    }
#endif
    return (uint64_t)v;
}

static mlkem_ntt_fn load_jit(const char *path, const char *off_str) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); fclose(f); exit(2); }
    long sz = ftell(f);
    if (sz <= 0 || sz > 16 * 1024 * 1024) {
        fprintf(stderr, "NATIVE_FAIL bad bin size %ld\n", sz);
        fclose(f);
        exit(2);
    }
    rewind(f);
    size_t bsz = (size_t)sz;
    uint64_t entry_off = parse_entry_off(off_str, bsz);
    uint8_t *tmp = (uint8_t *)malloc(bsz);
    if (!tmp) { perror("malloc"); fclose(f); exit(2); }
    if (fread(tmp, 1, bsz, f) != bsz) {
        fprintf(stderr, "NATIVE_FAIL short read on %s\n", path);
        free(tmp);
        fclose(f);
        exit(2);
    }
    fclose(f);
    size_t psz = (bsz + 4095u) & ~4095u;
#if defined(__APPLE__) && defined(__aarch64__)
    if (!pthread_jit_write_protect_supported_np()) {
        fprintf(stderr, "NATIVE_FAIL MAP_JIT write protect not available\n");
        free(tmp);
        exit(2);
    }
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap MAP_JIT"); free(tmp); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, bsz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, psz);
#else
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANON, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); free(tmp); exit(2); }
    memcpy(mem, tmp, bsz);
    if (mprotect(mem, psz, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect");
        free(tmp);
        exit(2);
    }
#if defined(__GNUC__) || defined(__clang__)
    __builtin___clear_cache((char *)mem, (char *)mem + bsz);
#endif
#endif
    free(tmp);
    return (mlkem_ntt_fn)((uint8_t *)mem + entry_off);
}
#else
extern void ode_heejsulqxiddsreh35ioqc47u57qjhd7xtxpoapjwczzf3cgr52q(
    uint8_t *out, const uint8_t *a, uint64_t an);
#endif

/* =========================================================================
 * Independent NIST FIPS 203 Algorithm 9 (Cooley-Tukey butterfly) C oracle
 * ========================================================================= */
#define MLKEM_Q 3329u

static uint32_t bitrev7_ref(uint32_t x) {
    uint32_t r = 0;
    for (int i = 0; i < 7; i++) {
        r = (r << 1) | (x & 1u);
        x >>= 1;
    }
    return r;
}

static uint32_t pow_zeta_ref(uint32_t e) {
    uint32_t res = 1u;
    uint32_t base = 17u;
    for (uint32_t i = 0; i < 8; i++) {
        if (e & 1u) res = (res * base) % MLKEM_Q;
        base = (base * base) % MLKEM_Q;
        e >>= 1;
    }
    return res;
}

static void byte_decode_12_ref(uint16_t f[256], const uint8_t b[384]) {
    for (size_t i = 0; i < 128; i++) {
        uint32_t b0 = b[3 * i];
        uint32_t b1 = b[3 * i + 1];
        uint32_t b2 = b[3 * i + 2];
        f[2 * i] = (uint16_t)((b0 | ((b1 & 0x0Fu) << 8)) % MLKEM_Q);
        f[2 * i + 1] = (uint16_t)(((b1 >> 4) | (b2 << 4)) % MLKEM_Q);
    }
}

static void byte_encode_12_ref(uint8_t b[384], const uint16_t f[256]) {
    for (size_t i = 0; i < 128; i++) {
        uint32_t c0 = f[2 * i];
        uint32_t c1 = f[2 * i + 1];
        b[3 * i] = (uint8_t)(c0 & 0xFFu);
        b[3 * i + 1] = (uint8_t)(((c0 >> 8) & 0x0Fu) | ((c1 & 0x0Fu) << 4));
        b[3 * i + 2] = (uint8_t)((c1 >> 4) & 0xFFu);
    }
}

/* FIPS 203 Algorithm 9: in-place Cooley-Tukey butterfly NTT. */
static void fips203_alg9_ntt_ref(uint16_t f[256]) {
    uint32_t k = 1u;
    for (size_t len = 128; len >= 2; len >>= 1) {
        for (size_t start = 0; start < 256; start += 2 * len) {
            uint32_t z = pow_zeta_ref(bitrev7_ref(k++));
            for (size_t j = start; j < start + len; j++) {
                uint32_t u = f[j];
                uint32_t t = (z * (uint32_t)f[j + len]) % MLKEM_Q;
                f[j] = (uint16_t)((u + t) % MLKEM_Q);
                f[j + len] = (uint16_t)((u + MLKEM_Q - t) % MLKEM_Q);
            }
        }
    }
}

static void mlkem_ntt_packed_ref(uint8_t out[384], const uint8_t in[384]) {
    uint16_t f[256];
    byte_decode_12_ref(f, in);
    fips203_alg9_ntt_ref(f);
    byte_encode_12_ref(out, f);
}

/* =========================================================================
 * Test harness with guard canaries, immutability checks, & FIPS 203 checks
 * ========================================================================= */
static int g_pass = 0;
static int g_fail = 0;

static void run_case(mlkem_ntt_fn fn, const char *name, const uint8_t in[384],
                     const uint8_t *expected_opt) {
    uint8_t in_buf[64 + 384 + 64];
    uint8_t out_buf[64 + 384 + 64];
    uint8_t ref[384];

    memset(in_buf, 0x5Au, sizeof(in_buf));
    memcpy(in_buf + 64, in, 384);
    memset(out_buf, 0xA5u, sizeof(out_buf));

    mlkem_ntt_packed_ref(ref, in);
    if (expected_opt && memcmp(ref, expected_opt, 384) != 0) {
        fprintf(stderr, "ORACLE_FAIL %s: Algorithm 9 oracle disagreed with explicit FIPS 203 vector\n", name);
        g_fail++;
        return;
    }

    fn(out_buf + 64, in_buf + 64, 384u);

    for (size_t i = 0; i < 64; i++) {
        if (out_buf[i] != 0xA5u || out_buf[64 + 384 + i] != 0xA5u) {
            fprintf(stderr, "NATIVE_FAIL %s: out buffer canary clobbered at %zu\n", name, i);
            g_fail++;
            return;
        }
        if (in_buf[i] != 0x5Au || in_buf[64 + 384 + i] != 0x5Au) {
            fprintf(stderr, "NATIVE_FAIL %s: in buffer canary clobbered at %zu\n", name, i);
            g_fail++;
            return;
        }
    }
    if (memcmp(in_buf + 64, in, 384) != 0) {
        fprintf(stderr, "NATIVE_FAIL %s: input polynomial mutated\n", name);
        g_fail++;
        return;
    }
    if (memcmp(out_buf + 64, ref, 384) != 0) {
        uint16_t got_f[256], ref_f[256];
        byte_decode_12_ref(got_f, out_buf + 64);
        byte_decode_12_ref(ref_f, ref);
        for (size_t i = 0; i < 256; i++) {
            if (got_f[i] != ref_f[i]) {
                fprintf(stderr, "NATIVE_FAIL %s: coeff[%zu] got=%u want=%u\n",
                        name, i, (unsigned)got_f[i], (unsigned)ref_f[i]);
                break;
            }
        }
        g_fail++;
        return;
    }
    g_pass++;
}

static uint64_t lcg_next(uint64_t *st) {
    *st = (*st * 6364136223846793005ULL) + 1442695040888963407ULL;
    return *st;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc != 3) {
        fprintf(stderr, "usage: %s <raw.bin> <entry_off>\n", argv[0]);
        return 2;
    }
    mlkem_ntt_fn fn = load_jit(argv[1], argv[2]);
#else
    (void)argc; (void)argv;
    mlkem_ntt_fn fn = ode_heejsulqxiddsreh35ioqc47u57qjhd7xtxpoapjwczzf3cgr52q;
#endif

    uint16_t poly[256], exp_poly[256];
    uint8_t in[384], exp_bytes[384];

    /* 1. Zero polynomial -> all-zero NTT */
    memset(in, 0, sizeof(in));
    memset(exp_bytes, 0, sizeof(exp_bytes));
    run_case(fn, "zero_poly", in, exp_bytes);

    /* 2. Constant 1 -> FIPS 203 NTT(1) == [1, 0, 1, 0, ...] */
    memset(poly, 0, sizeof(poly));
    poly[0] = 1;
    for (size_t i = 0; i < 256; i++) exp_poly[i] = (i % 2 == 0) ? 1u : 0u;
    byte_encode_12_ref(in, poly);
    byte_encode_12_ref(exp_bytes, exp_poly);
    run_case(fn, "fips203_ntt_1", in, exp_bytes);

    /* 3. Monomial X -> FIPS 203 NTT(X) == [0, 1, 0, 1, ...] */
    memset(poly, 0, sizeof(poly));
    poly[1] = 1;
    for (size_t i = 0; i < 256; i++) exp_poly[i] = (i % 2 == 1) ? 1u : 0u;
    byte_encode_12_ref(in, poly);
    byte_encode_12_ref(exp_bytes, exp_poly);
    run_case(fn, "fips203_ntt_X", in, exp_bytes);

    /* 4-8. Monomials X^2, X^3, X^127, X^128, X^255 */
    const size_t monos[5] = { 2, 3, 127, 128, 255 };
    for (size_t m = 0; m < 5; m++) {
        char nm[32];
        snprintf(nm, sizeof(nm), "monomial_X%zu", monos[m]);
        memset(poly, 0, sizeof(poly));
        poly[monos[m]] = 1;
        byte_encode_12_ref(in, poly);
        run_case(fn, nm, in, NULL);
    }

    /* 9. All max canonical coefficients 3328 = q - 1 */
    for (size_t i = 0; i < 256; i++) poly[i] = 3328u;
    byte_encode_12_ref(in, poly);
    run_case(fn, "all_q_minus_1", in, NULL);

    /* 10. All-0xFF raw bytes (every 12-bit input == 4095 >= 3329 -> 766) */
    memset(in, 0xFFu, sizeof(in));
    run_case(fn, "all_0xFF_noncanonical", in, NULL);

    /* 11. Boundary 12-bit values {0, 1, 1664, 1665, 3328, 3329, 3330, 4095} */
    const uint16_t bvals[8] = { 0, 1, 1664, 1665, 3328, 3329, 3330, 4095 };
    for (size_t i = 0; i < 128; i++) {
        uint32_t c0 = bvals[(2 * i) & 7u];
        uint32_t c1 = bvals[(2 * i + 1) & 7u];
        in[3 * i] = (uint8_t)(c0 & 0xFFu);
        in[3 * i + 1] = (uint8_t)(((c0 >> 8) & 0x0Fu) | ((c1 & 0x0Fu) << 4));
        in[3 * i + 2] = (uint8_t)((c1 >> 4) & 0xFFu);
    }
    run_case(fn, "boundary_12bit_values", in, NULL);

    /* 12. Linearity check on real silicon: NTT(a + b) == NTT(a) + NTT(b) mod 3329
     *     (checked byte-for-byte on canonical ByteEncode_12 output + guard canaries) */
    uint64_t rng = 0x20261203F1B5203ULL;
    uint16_t pa[256], pb[256], pab[256];
    uint8_t ba[384], bb[384], bab[384];
    uint8_t oa[64 + 384 + 64], ob[64 + 384 + 64], oab[64 + 384 + 64];
    uint8_t ba_snap[384], bb_snap[384], bab_snap[384];
    for (size_t i = 0; i < 256; i++) {
        pa[i] = (uint16_t)((lcg_next(&rng) >> 32) % MLKEM_Q);
        pb[i] = (uint16_t)((lcg_next(&rng) >> 32) % MLKEM_Q);
        pab[i] = (uint16_t)((pa[i] + pb[i]) % MLKEM_Q);
    }
    byte_encode_12_ref(ba, pa);
    byte_encode_12_ref(bb, pb);
    byte_encode_12_ref(bab, pab);
    memcpy(ba_snap, ba, 384);
    memcpy(bb_snap, bb, 384);
    memcpy(bab_snap, bab, 384);
    memset(oa, 0xA5u, sizeof(oa));
    memset(ob, 0xA5u, sizeof(ob));
    memset(oab, 0xA5u, sizeof(oab));
    fn(oa + 64, ba, 384u);
    fn(ob + 64, bb, 384u);
    fn(oab + 64, bab, 384u);
    uint16_t fa[256], fb[256], fsum[256];
    uint8_t exp_oab[384];
    byte_decode_12_ref(fa, oa + 64);
    byte_decode_12_ref(fb, ob + 64);
    for (size_t i = 0; i < 256; i++) fsum[i] = (uint16_t)((fa[i] + fb[i]) % MLKEM_Q);
    byte_encode_12_ref(exp_oab, fsum);
    int lin_ok = 1;
    for (size_t i = 0; i < 64; i++) {
        if (oa[i] != 0xA5u || oa[64 + 384 + i] != 0xA5u ||
            ob[i] != 0xA5u || ob[64 + 384 + i] != 0xA5u ||
            oab[i] != 0xA5u || oab[64 + 384 + i] != 0xA5u) {
            fprintf(stderr, "NATIVE_FAIL linearity: canary clobbered\n");
            lin_ok = 0;
            break;
        }
    }
    if (lin_ok && (memcmp(ba, ba_snap, 384) != 0 ||
                   memcmp(bb, bb_snap, 384) != 0 ||
                   memcmp(bab, bab_snap, 384) != 0)) {
        fprintf(stderr, "NATIVE_FAIL linearity: input mutated\n");
        lin_ok = 0;
    }
    if (lin_ok && memcmp(oab + 64, exp_oab, 384) != 0) {
        fprintf(stderr, "NATIVE_FAIL linearity: canonical encoded bytes mismatch\n");
        lin_ok = 0;
    }
    if (lin_ok) g_pass++; else g_fail++;

    /* 13-30. 18 deterministic PRNG polynomials (mix of canonical & raw 12-bit) */
    for (int t = 0; t < 18; t++) {
        char nm[32];
        snprintf(nm, sizeof(nm), "prng_%02d", t);
        if (t < 12) {
            for (size_t i = 0; i < 256; i++) {
                poly[i] = (uint16_t)((lcg_next(&rng) >> 32) % MLKEM_Q);
            }
            byte_encode_12_ref(in, poly);
        } else {
            for (size_t i = 0; i < 384; i++) {
                in[i] = (uint8_t)(lcg_next(&rng) >> 56);
            }
        }
        run_case(fn, nm, in, NULL);
    }

    if (g_fail > 0) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", g_fail, g_pass + g_fail);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", g_pass, g_pass + g_fail);
    return 0;
}
