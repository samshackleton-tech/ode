/* Real-silicon correctness harness for `aes128_gcm` (NIST SP 800-38D AES-128-GCM AEAD:
 * 16B AAD + 32B plaintext -> 32B ciphertext + 16B GMAC tag = 48B output; on-the-fly
 * FIPS 197 KeyExpansion + GCTR + GF(2^128) GHASH, zero lookup tables).
 * Contract ID (identical on x86_64 and arm64):
 *   ihr4vvkqncv7x2fagbzncqnvicwk3tog3iaglkxibju2g4jj5n6a
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*aes128_gcm_fn)(
    uint8_t out[48], const uint8_t msg[48], uint64_t mn, const uint8_t kiv[28], uint64_t kivn);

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
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || *end != '\0' || v >= (unsigned long long)max_sz) {
        fprintf(stderr, "invalid entry_off: %s (blob=%zu)\n", s, max_sz);
        exit(2);
    }
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((v & 3ULL) != 0) {
        fprintf(stderr, "misaligned arm64 entry_off: %llu\n", v);
        exit(2);
    }
#endif
    return (size_t)v;
}
static aes128_gcm_fn load_jit(const char *path, const char *entry_str) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0 || sz > (1L << 24)) { fprintf(stderr, "bad blob size: %ld\n", sz); exit(2); }
    if (fseek(f, 0, SEEK_SET) != 0) { perror("fseek"); exit(2); }
    size_t bsz = (size_t)sz;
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
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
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
    return (aes128_gcm_fn)((uint8_t *)mem + entry_off);
}
#else
extern void ode_ihr4vvkqncv7x2fagbzncqnvicwk3tog3iaglkxibju2g4jj5n6a(
    uint8_t out[48], const uint8_t msg[48], uint64_t mn, const uint8_t kiv[28], uint64_t kivn);
#endif

static const uint8_t REF_SBOX[256] = {
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16
};

static const uint8_t RCON[10] = {0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,0x1b,0x36};

static void ref_expand_key(uint8_t rk[176], const uint8_t key[16]) {
    memcpy(rk, key, 16);
    for (int r = 0; r < 10; r++) {
        int dst = 16 * (r + 1);
        uint8_t t[4] = {
            (uint8_t)(REF_SBOX[rk[dst - 3]] ^ RCON[r]),
            REF_SBOX[rk[dst - 2]],
            REF_SBOX[rk[dst - 1]],
            REF_SBOX[rk[dst - 4]]
        };
        for (int j = 0; j < 4; j++) rk[dst + j] = (uint8_t)(rk[dst - 16 + j] ^ t[j]);
        for (int j = 4; j < 16; j++) rk[dst + j] = (uint8_t)(rk[dst - 16 + j] ^ rk[dst + j - 4]);
    }
}

static uint8_t ref_xtime(uint8_t x) {
    return (uint8_t)((x << 1) ^ ((x & 0x80) ? 0x1b : 0x00));
}

static void ref_aes128_block(uint8_t out[16], const uint8_t in[16], const uint8_t rk[176]) {
    uint8_t s[16], t[16];
    for (int i = 0; i < 16; i++) s[i] = (uint8_t)(in[i] ^ rk[i]);
    static const int sr_idx[16] = {0,5,10,15, 4,9,14,3, 8,13,2,7, 12,1,6,11};
    for (int r = 1; r <= 10; r++) {
        for (int i = 0; i < 16; i++) t[i] = REF_SBOX[s[sr_idx[i]]];
        if (r < 10) {
            for (int c = 0; c < 4; c++) {
                uint8_t a = t[4*c], b = t[4*c+1], cc = t[4*c+2], d = t[4*c+3];
                uint8_t sum = (uint8_t)(a ^ b ^ cc ^ d);
                s[4*c + 0] = (uint8_t)(a ^ sum ^ ref_xtime((uint8_t)(a ^ b)));
                s[4*c + 1] = (uint8_t)(b ^ sum ^ ref_xtime((uint8_t)(b ^ cc)));
                s[4*c + 2] = (uint8_t)(cc ^ sum ^ ref_xtime((uint8_t)(cc ^ d)));
                s[4*c + 3] = (uint8_t)(d ^ sum ^ ref_xtime((uint8_t)(d ^ a)));
            }
        } else {
            memcpy(s, t, 16);
        }
        for (int i = 0; i < 16; i++) s[i] ^= rk[16 * r + i];
    }
    memcpy(out, s, 16);
}

static void ref_gf128_mul(uint8_t out[16], const uint8_t x[16], const uint8_t h[16]) {
    uint64_t zhi = 0, zlo = 0;
    uint64_t vhi = 0, vlo = 0;
    for (int i = 0; i < 8; i++) vhi = (vhi << 8) | h[i];
    for (int i = 0; i < 8; i++) vlo = (vlo << 8) | h[8 + i];
    for (int i = 0; i < 128; i++) {
        if ((x[i >> 3] >> (7 - (i & 7))) & 1) {
            zhi ^= vhi;
            zlo ^= vlo;
        }
        uint64_t lsb = vlo & 1;
        vlo = (vlo >> 1) | ((vhi & 1) << 63);
        vhi >>= 1;
        if (lsb) vhi ^= 0xE100000000000000ULL;
    }
    for (int i = 0; i < 8; i++) out[i] = (uint8_t)(zhi >> (56 - 8 * i));
    for (int i = 0; i < 8; i++) out[8 + i] = (uint8_t)(zlo >> (56 - 8 * i));
}

static void ref_aes128_gcm(uint8_t out[48], const uint8_t msg[48], const uint8_t kiv[28]) {
    uint8_t rk[176], H[16], zero[16] = {0}, cb[16], ks[16], ej0[16];
    ref_expand_key(rk, kiv);
    ref_aes128_block(H, zero, rk);
    memcpy(cb, kiv + 16, 12);
    cb[12] = 0; cb[13] = 0; cb[14] = 0; cb[15] = 1;
    ref_aes128_block(ej0, cb, rk);
    for (uint32_t blk = 0; blk < 2; blk++) {
        cb[15] = (uint8_t)(2 + blk);
        ref_aes128_block(ks, cb, rk);
        for (int i = 0; i < 16; i++) out[16 * blk + i] = (uint8_t)(msg[16 + 16 * blk + i] ^ ks[i]);
    }
    uint8_t y[16] = {0}, tmp[16];
    uint8_t lenblk[16] = {0,0,0,0, 0,0,0,128, 0,0,0,0, 0,0,1,0};
    const uint8_t *blocks[4] = { msg, out, out + 16, lenblk };
    for (int b = 0; b < 4; b++) {
        for (int i = 0; i < 16; i++) tmp[i] = (uint8_t)(y[i] ^ blocks[b][i]);
        ref_gf128_mul(y, tmp, H);
    }
    for (int i = 0; i < 16; i++) out[32 + i] = (uint8_t)(y[i] ^ ej0[i]);
}

static int run_vec(aes128_gcm_fn fn, const char *label, const uint8_t msg[48], const uint8_t kiv[28], const uint8_t *expect) {
    uint8_t got[48], want[48];
    ref_aes128_gcm(want, msg, kiv);
    if (expect && memcmp(want, expect, 48) != 0) {
        fprintf(stderr, "INTERNAL REF MISMATCH on %s\n", label);
        return 1;
    }
    memset(got, 0xA5, sizeof(got));
    fn(got, msg, 48, kiv, 28);
    if (memcmp(got, want, 48) != 0) {
        fprintf(stderr, "FAIL %s:\n  got : ", label);
        for (int i = 0; i < 48; i++) fprintf(stderr, "%02x", got[i]);
        fprintf(stderr, "\n  want: ");
        for (int i = 0; i < 48; i++) fprintf(stderr, "%02x", want[i]);
        fprintf(stderr, "\n");
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    aes128_gcm_fn fn = load_jit(argv[1], (argc >= 3) ? argv[2] : NULL);
#else
    (void)argc; (void)argv;
    aes128_gcm_fn fn = ode_ihr4vvkqncv7x2fagbzncqnvicwk3tog3iaglkxibju2g4jj5n6a;
#endif
    int fails = 0, checks = 0;

    /* 1. NIST SP 800-38D TC4-derived key/IV/AAD[0..15]/PT[0..31] */
    static const uint8_t nist_kiv[28] = {
        0xfe,0xff,0xe9,0x92,0x86,0x65,0x73,0x1c,0x6d,0x6a,0x8f,0x94,0x67,0x30,0x83,0x08,
        0xca,0xfe,0xba,0xbe,0xfa,0xce,0xdb,0xad,0xde,0xca,0xf8,0x88
    };
    static const uint8_t nist_msg[48] = {
        0xfe,0xed,0xfa,0xce,0xde,0xad,0xbe,0xef,0xfe,0xed,0xfa,0xce,0xde,0xad,0xbe,0xef,
        0xd9,0x31,0x32,0x25,0xf8,0x84,0x06,0xe5,0xa5,0x59,0x09,0xc5,0xaf,0xf5,0x26,0x9a,
        0x86,0xa7,0xa9,0x53,0x15,0x34,0xf7,0xda,0x2e,0x4c,0x30,0x3d,0x8a,0x31,0x8a,0x72
    };
    static const uint8_t nist_exp[48] = {
        0x42,0x83,0x1e,0xc2,0x21,0x77,0x74,0x24,0x4b,0x72,0x21,0xb7,0x84,0xd0,0xd4,0x9c,
        0xe3,0xaa,0x21,0x2f,0x2c,0x02,0xa4,0xe0,0x35,0xc1,0x7e,0x23,0x29,0xac,0xa1,0x2e,
        0x54,0xe4,0x5a,0xd0,0xab,0xf9,0x71,0xdf,0x29,0x68,0x70,0xd3,0x74,0x19,0x75,0x9a
    };
    fails += run_vec(fn, "NIST_TC4_16AAD_32PT", nist_msg, nist_kiv, nist_exp); checks++;

    /* 2. All-zeros (cross-checked against OpenSSL AESGCM(0^128, 0^96, 0^256, 0^128)) */
    uint8_t z_msg[48] = {0}, z_kiv[28] = {0};
    static const uint8_t z_exp[48] = {
        0x03,0x88,0xda,0xce,0x60,0xb6,0xa3,0x92,0xf3,0x28,0xc2,0xb9,0x71,0xb2,0xfe,0x78,
        0xf7,0x95,0xaa,0xab,0x49,0x4b,0x59,0x23,0xf7,0xfd,0x89,0xff,0x94,0x8b,0xc1,0xe0,
        0x39,0x69,0x1d,0x1a,0xb7,0x0a,0x22,0x08,0x4a,0xe9,0x33,0x7c,0x69,0x7c,0x3b,0xee
    };
    fails += run_vec(fn, "all_zeros", z_msg, z_kiv, z_exp); checks++;

    /* 3. All-0xFF */
    uint8_t ff_msg[48], ff_kiv[28];
    memset(ff_msg, 0xFF, 48);
    memset(ff_kiv, 0xFF, 28);
    fails += run_vec(fn, "all_ff", ff_msg, ff_kiv, NULL); checks++;

    /* 4. Single-bit sensitivity in AAD, PT, key, IV */
    uint8_t m2[48], k2[28];
    memcpy(m2, nist_msg, 48); m2[0] ^= 0x80;
    fails += run_vec(fn, "flip_aad_msb", m2, nist_kiv, NULL); checks++;
    memcpy(m2, nist_msg, 48); m2[47] ^= 0x01;
    fails += run_vec(fn, "flip_pt_lsb", m2, nist_kiv, NULL); checks++;
    memcpy(k2, nist_kiv, 28); k2[0] ^= 0x01;
    fails += run_vec(fn, "flip_key_b0", nist_msg, k2, NULL); checks++;
    memcpy(k2, nist_kiv, 28); k2[27] ^= 0x80;
    fails += run_vec(fn, "flip_iv_b11", nist_msg, k2, NULL); checks++;

    /* 5. 32 pseudorandom vectors */
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    for (int t = 0; t < 32; t++) {
        uint8_t pm[48], pk[28];
        for (int i = 0; i < 48; i++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; pm[i] = (uint8_t)(rng >> 56); }
        for (int i = 0; i < 28; i++) { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; pk[i] = (uint8_t)(rng >> 56); }
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "prng_%02d", t);
        fails += run_vec(fn, lbl, pm, pk, NULL); checks++;
    }

    if (fails) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", fails, checks);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", checks, checks);
    return 0;
}
