/* Real-silicon correctness harness for `chacha20_poly1305_seal` (RFC 8439 Section 2.8
 * AEAD_CHACHA20_POLY1305 over variable-length AAD 0..48 B and plaintext 0..192 B).
 * Contract ID (identical on x86_64 and arm64):
 *   ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q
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

typedef void (*aead_fn)(
    uint8_t out[208], const uint8_t *msg, uint64_t mn, uint64_t an,
    const uint8_t kn[44], uint64_t knn);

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
static aead_fn load_jit(const char *path, const char *entry_str) {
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
    return (aead_fn)((uint8_t *)mem + entry_off);
}
#else
extern void ode_ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q(
    uint8_t out[208], const uint8_t *msg, uint64_t mn, uint64_t an,
    const uint8_t kn[44], uint64_t knn);
#endif

/* Independent C reference:
 *  - Classic 16-word uint32_t RFC 8439 ChaCha20 block (different representation from Ode's 8x u64 pairs)
 *  - Classic 5x26-bit Donna-style RFC 8439 Poly1305 (different limb layout from Ode's 3x 44/44/42 limbs)
 */
static uint32_t u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static void store32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu); p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu); p[3] = (uint8_t)((v >> 24) & 0xFFu);
}
static void store64_le(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (8 * i)) & 0xFFu);
}
static uint32_t rotl32(uint32_t x, int n) { return (x << n) | (x >> (32 - n)); }

#define QR(x, a, b, c, d) do { \
    x[a] += x[b]; x[d] ^= x[a]; x[d] = rotl32(x[d], 16); \
    x[c] += x[d]; x[b] ^= x[c]; x[b] = rotl32(x[b], 12); \
    x[a] += x[b]; x[d] ^= x[a]; x[d] = rotl32(x[d], 8);  \
    x[c] += x[d]; x[b] ^= x[c]; x[b] = rotl32(x[b], 7);  \
} while (0)

static void ref_chacha20_block(uint8_t out[64], const uint8_t key[32], uint32_t ctr, const uint8_t nonce[12]) {
    uint32_t st[16], x[16];
    st[0] = 0x61707865u; st[1] = 0x3320646eu; st[2] = 0x79622d32u; st[3] = 0x6b206574u;
    for (int i = 0; i < 8; i++) st[4 + i] = u32_le(key + 4 * i);
    st[12] = ctr;
    for (int i = 0; i < 3; i++) st[13 + i] = u32_le(nonce + 4 * i);
    memcpy(x, st, sizeof(x));
    for (int r = 0; r < 10; r++) {
        QR(x, 0, 4,  8, 12); QR(x, 1, 5,  9, 13); QR(x, 2, 6, 10, 14); QR(x, 3, 7, 11, 15);
        QR(x, 0, 5, 10, 15); QR(x, 1, 6, 11, 12); QR(x, 2, 7,  8, 13); QR(x, 3, 4,  9, 14);
    }
    for (int i = 0; i < 16; i++) store32_le(out + 4 * i, x[i] + st[i]);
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

static void ref_aead_seal(
    uint8_t out[208], const uint8_t *msg, size_t mn, size_t an, const uint8_t kn[44])
{
    size_t pn = mn - an;
    uint8_t blk0[64], ks[64];
    ref_chacha20_block(blk0, kn, 0u, kn + 32);
    memset(out, 0, 208);

    for (size_t i = 0; i < pn; i++) {
        if ((i & 63u) == 0) ref_chacha20_block(ks, kn, (uint32_t)(1u + (i >> 6)), kn + 32);
        out[i] = msg[an + i] ^ ks[i & 63u];
    }

    uint8_t mac_in[48 + 16 + 192 + 16 + 16];
    size_t pos = 0;
    if (an > 0) { memcpy(mac_in + pos, msg, an); pos += an; }
    while (pos & 15u) mac_in[pos++] = 0;
    if (pn > 0) { memcpy(mac_in + pos, out, pn); pos += pn; }
    while (pos & 15u) mac_in[pos++] = 0;
    store64_le(mac_in + pos, (uint64_t)an); pos += 8;
    store64_le(mac_in + pos, (uint64_t)pn); pos += 8;
    ref_poly1305(out + pn, mac_in, pos, blk0);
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

static int run_vec(aead_fn fn, const char *label, const uint8_t *msg, size_t mn, size_t an,
                   const uint8_t kn[44], const uint8_t *fixed_ct, const uint8_t *fixed_tag) {
    size_t pn = mn - an;
    uint8_t guard[240];
    uint8_t want[208], msg_copy[240], kn_copy[44];
    memset(guard, 0x5A, sizeof(guard));
    uint8_t *got = guard + 16;
    memset(got, 0xA5, 208);
    if (mn > 0) memcpy(msg_copy, msg, mn);
    memcpy(kn_copy, kn, 44);

    ref_aead_seal(want, msg, mn, an, kn);
    if (fixed_ct && memcmp(want, fixed_ct, pn) != 0) {
        fprintf(stderr, "REF_BUG_CT %s\n", label); return 1;
    }
    if (fixed_tag && memcmp(want + pn, fixed_tag, 16) != 0) {
        fprintf(stderr, "REF_BUG_TAG %s\n", label); return 1;
    }

    fn(got, msg, (uint64_t)mn, (uint64_t)an, kn, 44ULL);

    for (size_t i = 0; i < 16; i++) {
        if (guard[i] != 0x5A || guard[16 + 208 + i] != 0x5A) {
            fprintf(stderr, "OOB_WRITE %s\n", label); return 1;
        }
    }
    if ((mn > 0 && memcmp(msg, msg_copy, mn) != 0) || memcmp(kn, kn_copy, 44) != 0) {
        fprintf(stderr, "INPUT_CLOBBERED %s\n", label); return 1;
    }
    if (memcmp(got, want, 208) != 0) {
        size_t first = 0;
        while (first < 208 && got[first] == want[first]) first++;
        fprintf(stderr, "FAIL %s (an=%zu pn=%zu first_diff=%zu): got=0x%02x want=0x%02x\n",
                label, an, pn, first, got[first], want[first]);
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    aead_fn fn = load_jit(argv[1], (argc >= 3) ? argv[2] : NULL);
#else
    (void)argc; (void)argv;
    aead_fn fn = ode_ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q;
#endif
    int fails = 0, checks = 0;
    uint8_t kn[44], msg[240], exp_ct[192], exp_tag[16];

    /* 1. Official RFC 8439 Section 2.8.2 Sunscreen vector (12 B AAD + 114 B PT) */
    hex_to_bytes(
        "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
        "070000004041424344454647", kn, 44);
    size_t an1 = hex_to_bytes("50515253c0c1c2c3c4c5c6c7", msg, 240);
    const char *sunscreen =
        "Ladies and Gentlemen of the class of '99: "
        "If I could offer you only one tip for the future, "
        "sunscreen would be it.";
    size_t pn1 = strlen(sunscreen);
    memcpy(msg + an1, sunscreen, pn1);
    size_t ct1_len = hex_to_bytes(
        "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
        "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
        "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
        "3ff4def08e4b7a9de576d26586cec64b6116", exp_ct, 192);
    hex_to_bytes("1ae10b594f09e26a7e902ecbd0600691", exp_tag, 16);
    if (an1 != 12 || pn1 != 114 || ct1_len != 114) { fprintf(stderr, "bad RFC 8439 fixture\n"); return 2; }
    fails += run_vec(fn, "RFC8439_2.8.2_sunscreen", msg, an1 + pn1, an1, kn, exp_ct, exp_tag); checks++;

    /* 2. OpenSSL EVP_chacha20_poly1305 independent counter=3 KAT (16 B AAD + 135 B PT; exercises blocks 0..3) */
    hex_to_bytes(
        "101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f"
        "a0a1a2a3a4a5a6a7a8a9aaab", kn, 44);
    size_t an2 = hex_to_bytes("c0c1c2c3c4c5c6c7c8c9cacbcccdcecf", msg, 240);
    for (size_t i = 0; i < 135; i++) msg[an2 + i] = (uint8_t)((i * 7 + 3) & 0xFFu);
    size_t ct2_len = hex_to_bytes(
        "1356cb424ec1e8aac3188b19be8bf8f028c5d2315389711825ae66a89e39d7de"
        "b61e3e1a4b5c652d606e13e7a77c1b7d789bf98e96efa1aacc6b9e5cbe4c9d81"
        "f4f104237e99bc3f88b6e3d3df9370a5ce74a59bd275eec2ea039de81ed2bb9e"
        "ebd7c30a00e335bcbfc4fa0e6ad0ea2cdc29c02db4f958ef28d95362cce3e90d"
        "3d9322e5a01ec9", exp_ct, 192);
    hex_to_bytes("3728c0459b3b33258e99fd68a375c055", exp_tag, 16);
    if (an2 != 16 || ct2_len != 135) { fprintf(stderr, "bad ctr3 fixture\n"); return 2; }
    fails += run_vec(fn, "OpenSSL_ctr3_a16_p135", msg, an2 + 135, an2, kn, exp_ct, exp_tag); checks++;

    /* 3. Boundary matrix covering empty/partial/exact/near-max/max AAD (0..48) and PT (0..192) */
    const size_t pairs[][2] = {
        {0, 0}, {0, 1}, {0, 64}, {0, 192},
        {1, 0}, {15, 15}, {16, 16}, {17, 17},
        {12, 63}, {12, 64}, {12, 65}, {32, 128},
        {47, 127}, {47, 129}, {48, 0}, {48, 191}, {48, 192}
    };
    for (size_t idx = 0; idx < sizeof(pairs) / sizeof(pairs[0]); idx++) {
        size_t an = pairs[idx][0], pn = pairs[idx][1], mn = an + pn;
        for (int j = 0; j < 44; j++) kn[j] = (uint8_t)((j * 29 + an * 7 + pn * 13 + 5) & 0xFFu);
        for (size_t j = 0; j < mn; j++) msg[j] = (uint8_t)((j * 43 + an * 11 + pn * 3 + 17) & 0xFFu);
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "edge_a%zu_p%zu", an, pn);
        fails += run_vec(fn, lbl, msg, mn, an, kn, NULL, NULL); checks++;
    }

    /* 4. Overlapping read-only `msg` and `kn` alias test (permitted by contract) */
    for (size_t j = 0; j < 96; j++) msg[j] = (uint8_t)((j * 31 + 19) & 0xFFu);
    fails += run_vec(fn, "alias_msg_kn", msg, 96, 20, msg + 4, NULL, NULL); checks++;

    /* 5. All-0x00 and All-0xFF max-length (48 B AAD + 192 B PT) stress cases */
    memset(kn, 0x00, 44); memset(msg, 0x00, 240);
    fails += run_vec(fn, "all_00_max", msg, 240, 48, kn, NULL, NULL); checks++;
    memset(kn, 0xFF, 44); memset(msg, 0xFF, 240);
    fails += run_vec(fn, "all_ff_max", msg, 240, 48, kn, NULL, NULL); checks++;

    /* 6. 32 deterministic pseudorandom vectors across (0..48, 0..192) */
    uint64_t rng = 0x4348414348413230ULL;
    for (int t = 0; t < 32; t++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        size_t an = (size_t)((rng >> 48) % 49u);
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        size_t pn = (size_t)((rng >> 48) % 193u);
        size_t mn = an + pn;
        for (int j = 0; j < 44; j++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; kn[j] = (uint8_t)(rng >> 56); }
        for (size_t j = 0; j < mn; j++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; msg[j] = (uint8_t)(rng >> 56); }
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "prng_%02d", t);
        fails += run_vec(fn, lbl, msg, mn, an, kn, NULL, NULL); checks++;
    }

    if (fails) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", fails, checks);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", checks, checks);
    return 0;
}
