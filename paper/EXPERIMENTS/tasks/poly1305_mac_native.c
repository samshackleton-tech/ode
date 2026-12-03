/* Real-silicon correctness harness for `poly1305_mac` (RFC 8439 Poly1305 one-time
 * authenticator over variable-length messages 0..256 B, mod 2^130 - 5).
 * Contract ID (identical on x86_64 and arm64):
 *   zr4nje3clq3bhsm5sr74zh5hnhbpifsoiunvtachxo7amiinwhkq
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*poly1305_fn)(
    uint8_t tag[16], const uint8_t *msg, uint64_t mn, const uint8_t key[32], uint64_t kn);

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
static poly1305_fn load_jit(const char *path, const char *entry_str) {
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
    return (poly1305_fn)((uint8_t *)mem + entry_off);
}
#else
extern void ode_zr4nje3clq3bhsm5sr74zh5hnhbpifsoiunvtachxo7amiinwhkq(
    uint8_t tag[16], const uint8_t *msg, uint64_t mn, const uint8_t key[32], uint64_t kn);
#endif

/* Independent C reference: classic 5x26-bit Donna-style RFC 8439 Poly1305 (completely different limb layout from 3x44/44/42). */
static uint32_t u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static void store32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu); p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu); p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static void ref_poly1305(uint8_t out[16], const uint8_t *msg, size_t mn, const uint8_t key[32]) {
    uint32_t r0 = (u32_le(key + 0)) & 0x3ffffffu;
    uint32_t r1 = (u32_le(key + 3) >> 2) & 0x3ffff03u;
    uint32_t r2 = (u32_le(key + 6) >> 4) & 0x3ffc0ffu;
    uint32_t r3 = (u32_le(key + 9) >> 6) & 0x3f03fffu;
    uint32_t r4 = (u32_le(key + 12) >> 8) & 0x00fffffu;

    uint32_t s1 = r1 * 5u, s2 = r2 * 5u, s3 = r3 * 5u, s4 = r4 * 5u;
    uint32_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    size_t off = 0;
    while (off < mn) {
        uint8_t blk[17];
        memset(blk, 0, sizeof(blk));
        size_t take = (mn - off >= 16) ? 16 : (mn - off);
        memcpy(blk, msg + off, take);
        blk[take] = 1;

        h0 += (u32_le(blk + 0)) & 0x3ffffffu;
        h1 += (u32_le(blk + 3) >> 2) & 0x3ffffffu;
        h2 += (u32_le(blk + 6) >> 4) & 0x3ffffffu;
        h3 += (u32_le(blk + 9) >> 6) & 0x3ffffffu;
        h4 += (u32_le(blk + 12) >> 8) | ((uint32_t)blk[16] << 24);

        uint64_t d0 = (uint64_t)h0 * r0 + (uint64_t)h1 * s4 + (uint64_t)h2 * s3 + (uint64_t)h3 * s2 + (uint64_t)h4 * s1;
        uint64_t d1 = (uint64_t)h0 * r1 + (uint64_t)h1 * r0 + (uint64_t)h2 * s4 + (uint64_t)h3 * s3 + (uint64_t)h4 * s2;
        uint64_t d2 = (uint64_t)h0 * r2 + (uint64_t)h1 * r1 + (uint64_t)h2 * r0 + (uint64_t)h3 * s4 + (uint64_t)h4 * s3;
        uint64_t d3 = (uint64_t)h0 * r3 + (uint64_t)h1 * r2 + (uint64_t)h2 * r1 + (uint64_t)h3 * r0 + (uint64_t)h4 * s4;
        uint64_t d4 = (uint64_t)h0 * r4 + (uint64_t)h1 * r3 + (uint64_t)h2 * r2 + (uint64_t)h3 * r1 + (uint64_t)h4 * r0;

        uint32_t c;
        c = (uint32_t)(d0 >> 26); h0 = (uint32_t)d0 & 0x3ffffffu; d1 += c;
        c = (uint32_t)(d1 >> 26); h1 = (uint32_t)d1 & 0x3ffffffu; d2 += c;
        c = (uint32_t)(d2 >> 26); h2 = (uint32_t)d2 & 0x3ffffffu; d3 += c;
        c = (uint32_t)(d3 >> 26); h3 = (uint32_t)d3 & 0x3ffffffu; d4 += c;
        c = (uint32_t)(d4 >> 26); h4 = (uint32_t)d4 & 0x3ffffffu; h0 += c * 5u;
        c = h0 >> 26; h0 &= 0x3ffffffu; h1 += c;
        off += 16;
    }

    uint32_t c;
    c = h1 >> 26; h1 &= 0x3ffffffu; h2 += c;
    c = h2 >> 26; h2 &= 0x3ffffffu; h3 += c;
    c = h3 >> 26; h3 &= 0x3ffffffu; h4 += c;
    c = h4 >> 26; h4 &= 0x3ffffffu; h0 += c * 5u;
    c = h0 >> 26; h0 &= 0x3ffffffu; h1 += c;

    uint32_t g0 = h0 + 5u; c = g0 >> 26; g0 &= 0x3ffffffu;
    uint32_t g1 = h1 + c;  c = g1 >> 26; g1 &= 0x3ffffffu;
    uint32_t g2 = h2 + c;  c = g2 >> 26; g2 &= 0x3ffffffu;
    uint32_t g3 = h3 + c;  c = g3 >> 26; g3 &= 0x3ffffffu;
    uint32_t g4 = h4 + c - (1u << 26);

    uint32_t mask = (g4 >> 31) - 1u;
    g0 &= mask; g1 &= mask; g2 &= mask; g3 &= mask; g4 &= mask;
    mask = ~mask;
    h0 = (h0 & mask) | g0; h1 = (h1 & mask) | g1; h2 = (h2 & mask) | g2;
    h3 = (h3 & mask) | g3; h4 = (h4 & mask) | g4;

    uint64_t f;
    h0 = (h0 | (h1 << 26)) & 0xffffffffu;
    h1 = ((h1 >> 6) | (h2 << 20)) & 0xffffffffu;
    h2 = ((h2 >> 12) | (h3 << 14)) & 0xffffffffu;
    h3 = ((h3 >> 18) | (h4 << 8)) & 0xffffffffu;

    f = (uint64_t)h0 + u32_le(key + 16);             h0 = (uint32_t)f;
    f = (uint64_t)h1 + u32_le(key + 20) + (f >> 32); h1 = (uint32_t)f;
    f = (uint64_t)h2 + u32_le(key + 24) + (f >> 32); h2 = (uint32_t)f;
    f = (uint64_t)h3 + u32_le(key + 28) + (f >> 32); h3 = (uint32_t)f;

    store32_le(out + 0, h0); store32_le(out + 4, h1);
    store32_le(out + 8, h2); store32_le(out + 12, h3);
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t hex_to_bytes(const char *hex, uint8_t *out, size_t cap) {
    size_t len = strlen(hex);
    if ((len & 1u) != 0 || (len / 2) > cap) { fprintf(stderr, "bad hex fixture\n"); exit(2); }
    for (size_t i = 0; i < len / 2; i++) {
        int hi = hex_nibble(hex[2 * i]), lo = hex_nibble(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) { fprintf(stderr, "bad hex char\n"); exit(2); }
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return len / 2;
}

static int run_vec(poly1305_fn fn, const char *label, const uint8_t *msg, size_t mn,
                   const uint8_t key[32], const uint8_t *fixed_exp) {
    uint8_t got[16], want[16];
    memset(got, 0xA5, sizeof(got));
    ref_poly1305(want, msg, mn, key);
    if (fixed_exp && memcmp(want, fixed_exp, 16) != 0) {
        fprintf(stderr, "REF_BUG %s\n", label);
        return 1;
    }
    fn(got, msg, (uint64_t)mn, key, 32ULL);
    if (memcmp(got, want, 16) != 0) {
        fprintf(stderr, "FAIL %s (mn=%zu):\n  got : ", label, mn);
        for (int i = 0; i < 16; i++) fprintf(stderr, "%02x", got[i]);
        fprintf(stderr, "\n  want: ");
        for (int i = 0; i < 16; i++) fprintf(stderr, "%02x", want[i]);
        fprintf(stderr, "\n");
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    poly1305_fn fn = load_jit(argv[1], (argc >= 3) ? argv[2] : NULL);
#else
    (void)argc; (void)argv;
    poly1305_fn fn = ode_zr4nje3clq3bhsm5sr74zh5hnhbpifsoiunvtachxo7amiinwhkq;
#endif
    int fails = 0, checks = 0;
    uint8_t key[32], msg[256], exp[16];

    /* 1. Official RFC 8439 Section 2.5.2 (34 B) */
    hex_to_bytes("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b", key, 32);
    hex_to_bytes("a8061dc1305136c6c22b8baf0c0127a9", exp, 16);
    const char *m252 = "Cryptographic Forum Research Group";
    fails += run_vec(fn, "RFC8439_2.5.2", (const uint8_t *)m252, strlen(m252), key, exp); checks++;

    /* 2. Zero-r derived vector (r = 0, s nonzero -> tag == s; cross-checked vs OpenSSL Poly1305) */
    hex_to_bytes("0000000000000000000000000000000036e5f6b5c5e06070f0efca96227a863e", key, 32);
    hex_to_bytes("36e5f6b5c5e06070f0efca96227a863e", exp, 16);
    const char *m_zr = "Any submission to the IETF intended by the Contributor for publi";
    fails += run_vec(fn, "zero_r_pad_only", (const uint8_t *)m_zr, strlen(m_zr), key, exp); checks++;

    /* 3. Official RFC 8439 Appendix A.3 #5 (r = 2, 16x 0xff, carry wraparound near 2^130 - 5) */
    hex_to_bytes("0200000000000000000000000000000000000000000000000000000000000000", key, 32);
    hex_to_bytes("03000000000000000000000000000000", exp, 16);
    memset(msg, 0xFF, 16);
    fails += run_vec(fn, "RFC8439_A3_5_wrap", msg, 16, key, exp); checks++;

    /* 4. Official RFC 8439 Appendix A.3 #7 (r = 1, 3-block sum = 5 * 2^128 -> residue 2^128 + 5) */
    hex_to_bytes("0100000000000000000000000000000000000000000000000000000000000000", key, 32);
    hex_to_bytes("05000000000000000000000000000000", exp, 16);
    size_t n4 = hex_to_bytes("fffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffff11000000000000000000000000000000", msg, 256);
    fails += run_vec(fn, "RFC8439_A3_7_wrap3", msg, n4, key, exp); checks++;

    /* 5. Exact p = 2^130 - 5 reduction boundary triplet: p - 1, p (tag == 0), p + 1 (cross-checked vs OpenSSL) */
    hex_to_bytes("0100000000000000000000000000000000000000000000000000000000000000", key, 32);
    size_t np = hex_to_bytes("fffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffff", msg, 256);
    hex_to_bytes("faffffffffffffffffffffffffffffff", exp, 16);
    fails += run_vec(fn, "exact_p_minus_1", msg, np, key, exp); checks++;
    msg[16] = 0xFC;
    hex_to_bytes("00000000000000000000000000000000", exp, 16);
    fails += run_vec(fn, "exact_p_zero", msg, np, key, exp); checks++;
    msg[16] = 0xFD;
    hex_to_bytes("01000000000000000000000000000000", exp, 16);
    fails += run_vec(fn, "exact_p_plus_1", msg, np, key, exp); checks++;

    /* 6. Custom regression: nontrivial key + 48 B of 0xFF (cross-checked vs OpenSSL Poly1305) */
    hex_to_bytes("a0f3080000f46400d0c7e9076c834403dd34f570d7524f3c864e7b57c162328a", key, 32);
    hex_to_bytes("4fc89e8f736c2d8ea1b8c3696a2ea8a1", exp, 16);
    memset(msg, 0xFF, 48);
    fails += run_vec(fn, "custom_ff48", msg, 48, key, exp); checks++;

    /* 6. Boundary lengths 0, 1, 15, 16, 17, 31, 32, 63, 64, 160, 255, 256 */
    const size_t lens[] = {0, 1, 15, 16, 17, 31, 32, 63, 64, 160, 255, 256};
    for (size_t i = 0; i < sizeof(lens) / sizeof(lens[0]); i++) {
        size_t ln = lens[i];
        for (int j = 0; j < 32; j++) key[j] = (uint8_t)((j * 37 + ln * 13 + 7) & 0xFFu);
        for (size_t j = 0; j < ln; j++) msg[j] = (uint8_t)((j * 53 + ln * 19 + 3) & 0xFFu);
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "len_%zu", ln);
        fails += run_vec(fn, lbl, msg, ln, key, NULL); checks++;
    }

    /* 7. All-0xFF key + 256 B all-0xFF (max limb carry stress) */
    memset(key, 0xFF, 32);
    memset(msg, 0xFF, 256);
    fails += run_vec(fn, "all_ff_256", msg, 256, key, NULL); checks++;

    /* 8. 48 deterministic pseudorandom vectors across lengths 0..256 */
    uint64_t rng = 0x504F4C5931333035ULL;
    for (int t = 0; t < 48; t++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        size_t ln = (size_t)((rng >> 48) % 257u);
        for (int j = 0; j < 32; j++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; key[j] = (uint8_t)(rng >> 56); }
        for (size_t j = 0; j < ln; j++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; msg[j] = (uint8_t)(rng >> 56); }
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "prng_%02d", t);
        fails += run_vec(fn, lbl, msg, ln, key, NULL); checks++;
    }

    if (fails) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", fails, checks);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", checks, checks);
    return 0;
}
