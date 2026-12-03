/* Real-silicon correctness harness for `x25519_scalarmult` (RFC 7748 Section 5
 * X25519 elliptic-curve Diffie-Hellman scalar multiplication modulo p = 2^255 - 19).
 * Contract ID (identical on x86_64 and arm64):
 *   nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q
 *
 * NOTE: The `NATIVE_JIT_BIN` loader is invoked only by the verification runner on
 * `.text` extracted (with internal `.rela.text` branch relocations resolved) from an
 * ELF64 object file that has already returned `shown` for the contract above under
 * `odeverify` and `ode-verify2`.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*x25519_fn)(
    uint8_t out[32], const uint8_t scalar[32], uint64_t sn,
    const uint8_t u_in[32], uint64_t un);

#ifdef NATIVE_JIT_BIN
#include <errno.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static size_t parse_entry_off(const char *s, size_t max_sz) {
    if (!s || !*s) { fprintf(stderr, "empty entry_off\n"); exit(2); }
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') { fprintf(stderr, "invalid entry_off: %s\n", s); exit(2); }
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || *end != '\0' || v >= (unsigned long long)max_sz) {
        fprintf(stderr, "invalid entry_off: %s (blob=%zu)\n", s, max_sz);
        exit(2);
    }
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((v & 3ULL) != 0 || max_sz < 4 || v > (unsigned long long)(max_sz - 4)) {
        fprintf(stderr, "misaligned/truncated arm64 entry_off: %llu (blob=%zu)\n", v, max_sz);
        exit(2);
    }
#endif
    return (size_t)v;
}
static x25519_fn load_jit(const char *path, const char *entry_str) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0 || sz > (1L << 24)) { fprintf(stderr, "bad blob size: %ld\n", sz); exit(2); }
    if (fseek(f, 0, SEEK_SET) != 0) { perror("fseek"); exit(2); }
    size_t bsz = (size_t)sz;
#if defined(__aarch64__) || defined(_M_ARM64)
    if (bsz < 4) { fprintf(stderr, "arm64 blob < 4 B: %zu\n", bsz); exit(2); }
#endif
    size_t entry_off = entry_str ? parse_entry_off(entry_str, bsz) : 0;
    uint8_t *tmp = (uint8_t *)malloc(bsz);
    if (!tmp) { perror("malloc"); exit(2); }
    if (fread(tmp, 1, bsz, f) != bsz) { perror("fread"); exit(2); }
    fclose(f);
    long ps_raw = sysconf(_SC_PAGESIZE);
    if (ps_raw <= 0) { fprintf(stderr, "bad pagesize\n"); exit(2); }
    size_t ps = (size_t)ps_raw;
    size_t map_sz = ((bsz + ps - 1u) / ps) * ps;
    if (map_sz < ps) map_sz = ps;
#ifdef __APPLE__
    if (!pthread_jit_write_protect_supported_np()) {
        fprintf(stderr, "MAP_JIT per-thread write protection not supported\n");
        free(tmp);
        exit(2);
    }
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, bsz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, bsz);
#else
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); exit(2); }
    memcpy(mem, tmp, bsz);
    if (mprotect(mem, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(2); }
#if defined(__GNUC__) || defined(__clang__)
    __builtin___clear_cache((char *)mem, (char *)mem + bsz);
#endif
#endif
    free(tmp);
    return (x25519_fn)((uint8_t *)mem + entry_off);
}
#else
extern void ode_nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q(
    uint8_t out[32], const uint8_t scalar[32], uint64_t sn,
    const uint8_t u_in[32], uint64_t un);
#endif

/* Independent C reference: classic 16x16-bit signed TweetNaCl-style Curve25519
 * (completely different limb layout and reduction from Ode's 5x51-bit / 4x64-bit unsigned limbs).
 */
typedef int64_t gf[16];
static const gf _121665 = {0xDB41, 1, 0,0,0,0,0,0,0,0,0,0,0,0,0,0};

/* Portable floor division by 2^16 for signed 64-bit limbs (avoids implementation-defined
 * negative right-shift and UB negative left-shift in C99/C11/C17). */
static int64_t floor_div_65536(int64_t x) {
    int64_t q = x / INT64_C(65536);
    if (x < 0 && (x % INT64_C(65536)) != 0) q -= 1;
    return q;
}

static void car25519(gf o) {
    for (int i = 0; i < 16; i++) {
        o[i] += INT64_C(65536);
        int64_t c = floor_div_65536(o[i]);
        o[(i + 1) * (i < 15)] += (c - 1) + INT64_C(37) * (c - 1) * (i == 15);
        o[i] -= c * INT64_C(65536);
    }
}
static void sel25519(gf p, gf q, int b) {
    uint64_t mask = (b != 0) ? ~UINT64_C(0) : UINT64_C(0);
    for (int i = 0; i < 16; i++) {
        uint64_t up = (uint64_t)p[i];
        uint64_t uq = (uint64_t)q[i];
        uint64_t t = mask & (up ^ uq);
        p[i] = (int64_t)(up ^ t);
        q[i] = (int64_t)(uq ^ t);
    }
}
static void pack25519(uint8_t *o, const gf n) {
    gf m, t;
    for (int i = 0; i < 16; i++) t[i] = n[i];
    car25519(t); car25519(t); car25519(t);
    for (int j = 0; j < 2; j++) {
        m[0] = t[0] - 0xffed;
        for (int i = 1; i < 15; i++) {
            int64_t borrow = (m[i - 1] < 0) ? 1 : 0;
            m[i] = t[i] - 0xffff - borrow;
            m[i - 1] &= 0xffff;
        }
        int64_t borrow14 = (m[14] < 0) ? 1 : 0;
        m[15] = t[15] - 0x7fff - borrow14;
        int b = (m[15] < 0) ? 1 : 0;
        m[14] &= 0xffff;
        sel25519(t, m, 1 - b);
    }
    for (int i = 0; i < 16; i++) {
        o[2 * i] = (uint8_t)(t[i] & 0xff);
        o[2 * i + 1] = (uint8_t)((t[i] >> 8) & 0xff);
    }
}
static void unpack25519(gf o, const uint8_t *n) {
    for (int i = 0; i < 16; i++) o[i] = (int64_t)n[2 * i] + ((int64_t)n[2 * i + 1] << 8);
    o[15] &= 0x7fff;
}
static void A(gf o, const gf a, const gf b) { for (int i = 0; i < 16; i++) o[i] = a[i] + b[i]; }
static void Z(gf o, const gf a, const gf b) { for (int i = 0; i < 16; i++) o[i] = a[i] - b[i]; }
static void M(gf o, const gf a, const gf b) {
    int64_t t[31];
    for (int i = 0; i < 31; i++) t[i] = 0;
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            t[i + j] += a[i] * b[j];
    for (int i = 0; i < 15; i++) t[i] += 38 * t[i + 16];
    for (int i = 0; i < 16; i++) o[i] = t[i];
    car25519(o); car25519(o);
}
static void S(gf o, const gf a) { M(o, a, a); }
static void inv25519(gf o, const gf i) {
    gf c;
    for (int a = 0; a < 16; a++) c[a] = i[a];
    for (int a = 253; a >= 0; a--) {
        S(c, c);
        if (a != 2 && a != 4) M(c, c, i);
    }
    for (int a = 0; a < 16; a++) o[a] = c[a];
}

static void ref_x25519(uint8_t q[32], const uint8_t n[32], const uint8_t p[32]) {
    uint8_t z[32];
    int64_t x[80];
    gf a, b, c, d, e, f;
    for (int i = 0; i < 32; i++) z[i] = n[i];
    z[0] &= 248;
    z[31] = (uint8_t)((z[31] & 127) | 64);
    unpack25519(x, p);
    for (int i = 0; i < 16; i++) {
        b[i] = x[i];
        d[i] = a[i] = c[i] = 0;
    }
    a[0] = d[0] = 1;
    for (int i = 254; i >= 0; i--) {
        int r = (z[i >> 3] >> (i & 7)) & 1;
        sel25519(a, b, r);
        sel25519(c, d, r);
        A(e, a, c); Z(a, a, c);
        A(c, b, d); Z(b, b, d);
        S(d, e); S(f, a);
        M(a, c, a); M(c, b, e);
        A(e, a, c); Z(a, a, c);
        S(b, a); Z(c, d, f);
        M(a, c, _121665); A(a, a, d);
        M(c, c, a); M(a, d, f);
        M(d, b, x); S(b, e);
        sel25519(a, b, r);
        sel25519(c, d, r);
    }
    for (int i = 0; i < 16; i++) {
        x[i + 16] = a[i]; x[i + 32] = c[i]; x[i + 48] = b[i]; x[i + 64] = d[i];
    }
    inv25519(x + 32, x + 32);
    M(x + 16, x + 16, x + 32);
    pack25519(q, x + 16);
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}
static void hex32(const char *hex, uint8_t out[32]) {
    if (strlen(hex) != 64) { fprintf(stderr, "bad hex32 len\n"); exit(2); }
    for (int i = 0; i < 32; i++) {
        int hi = hex_nibble(hex[2 * i]), lo = hex_nibble(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) { fprintf(stderr, "bad hex char\n"); exit(2); }
        out[i] = (uint8_t)((hi << 4) | lo);
    }
}

static int run_vec(x25519_fn fn, const char *label, const uint8_t k[32], const uint8_t u[32],
                   const uint8_t *fixed_exp) {
    uint8_t guard[64], want[32], k_copy[32], u_copy[32];
    memset(guard, 0x5A, sizeof(guard));
    uint8_t *got = guard + 16;
    memset(got, 0xA5, 32);
    memcpy(k_copy, k, 32);
    memcpy(u_copy, u, 32);

    ref_x25519(want, k, u);
    if (fixed_exp && memcmp(want, fixed_exp, 32) != 0) {
        fprintf(stderr, "REF_BUG %s\n", label); return 1;
    }

    fn(got, k, 32ULL, u, 32ULL);

    for (int i = 0; i < 16; i++) {
        if (guard[i] != 0x5A || guard[48 + i] != 0x5A) {
            fprintf(stderr, "OOB_WRITE %s\n", label); return 1;
        }
    }
    if (memcmp(k, k_copy, 32) != 0 || memcmp(u, u_copy, 32) != 0) {
        fprintf(stderr, "INPUT_CLOBBERED %s\n", label); return 1;
    }
    if (memcmp(got, want, 32) != 0) {
        fprintf(stderr, "FAIL %s:\n  got : ", label);
        for (int i = 0; i < 32; i++) fprintf(stderr, "%02x", got[i]);
        fprintf(stderr, "\n  want: ");
        for (int i = 0; i < 32; i++) fprintf(stderr, "%02x", want[i]);
        fprintf(stderr, "\n");
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc != 3) { fprintf(stderr, "usage: %s <raw.bin> <entry_off>\n", argv[0]); return 2; }
    x25519_fn fn = load_jit(argv[1], argv[2]);
#else
    (void)argc; (void)argv;
    x25519_fn fn = ode_nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q;
#endif
    int fails = 0, checks = 0;
    uint8_t k[32], u[32], exp[32], ka[32], kb[32], pa[32], pb[32], base9[32];
    memset(base9, 0, 32); base9[0] = 9;

    /* 1. Official RFC 7748 Section 5.2 Vector 1 */
    hex32("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k);
    hex32("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u);
    hex32("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552", exp);
    fails += run_vec(fn, "RFC7748_5.2_vec1", k, u, exp); checks++;

    /* 2. Official RFC 7748 Section 5.2 Vector 2 */
    hex32("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", k);
    hex32("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493", u);
    hex32("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957", exp);
    fails += run_vec(fn, "RFC7748_5.2_vec2", k, u, exp); checks++;

    /* 3. Official RFC 7748 Section 5.2 1-iteration from k = u = 9 */
    hex32("422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079", exp);
    fails += run_vec(fn, "RFC7748_5.2_iter1", base9, base9, exp); checks++;

    /* 4-7. Official RFC 7748 Section 6.1: two base-point products and two agreement products */
    hex32("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", ka);
    hex32("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb", kb);
    hex32("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a", pa);
    hex32("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f", pb);
    hex32("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", exp);
    fails += run_vec(fn, "RFC7748_6.1_key1_pub", ka, base9, pa); checks++;
    fails += run_vec(fn, "RFC7748_6.1_key2_pub", kb, base9, pb); checks++;
    fails += run_vec(fn, "RFC7748_6.1_key1_agree", ka, pb, exp); checks++;
    fails += run_vec(fn, "RFC7748_6.1_key2_agree", kb, pa, exp); checks++;

    /* 8-17. Edge cases: low-order points (0, 1, p-1 -> 0), non-canonical u=p & u=p+9,
     * bit-255 ignored, clamp-bit invariance, all-00/FF scalars, aliased scalar==u_in */
    memset(u, 0, 32); memset(exp, 0, 32);
    fails += run_vec(fn, "edge_u_zero", ka, u, exp); checks++;
    u[0] = 1;
    fails += run_vec(fn, "edge_u_one", ka, u, exp); checks++;
    hex32("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f", u); /* p - 1 -> 0 */
    fails += run_vec(fn, "edge_u_p_minus_1", ka, u, exp); checks++;
    hex32("edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f", u); /* p -> 0 */
    fails += run_vec(fn, "edge_u_eq_p", ka, u, exp); checks++;
    hex32("f6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f", u); /* p + 9 -> 9 */
    fails += run_vec(fn, "edge_u_p_plus_9", ka, u, pa); checks++;
    memcpy(u, pb, 32); u[31] |= 0x80; /* bit 255 set MUST be ignored */
    hex32("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", exp);
    fails += run_vec(fn, "edge_u_bit255_ignored", ka, u, exp); checks++;
    memcpy(k, ka, 32); k[0] ^= 0x07; k[31] ^= 0xC0; /* flip all 5 clamped bits -> identical output */
    fails += run_vec(fn, "edge_clamp_invariance", k, base9, pa); checks++;
    memset(k, 0x00, 32);
    fails += run_vec(fn, "edge_k_all_00", k, base9, NULL); checks++;
    memset(k, 0xFF, 32);
    fails += run_vec(fn, "edge_k_all_ff", k, base9, NULL); checks++;
    /* Overlapping read-only scalar == u_in (permitted by contract) */
    fails += run_vec(fn, "edge_alias_k_eq_u", ka, ka, NULL); checks++;

    /* 18-26. 9 deterministic pseudorandom vectors (incl. random bit-255 set) */
    uint64_t rng = 0x583235353139ULL;
    for (int t = 0; t < 9; t++) {
        for (int j = 0; j < 32; j++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; k[j] = (uint8_t)(rng >> 56); }
        for (int j = 0; j < 32; j++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; u[j] = (uint8_t)(rng >> 56); }
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "prng_%02d", t);
        fails += run_vec(fn, lbl, k, u, NULL); checks++;
    }

    if (fails) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", fails, checks);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", checks, checks);
    return 0;
}
