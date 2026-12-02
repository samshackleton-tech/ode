/* Real-silicon correctness harness for `aes128_ctr64` (NIST SP 800-38A AES-128-CTR,
 * 4 blocks = 64 bytes, on-the-fly FIPS 197 key expansion, zero lookup tables).
 * Contract ID (identical on x86_64 and arm64):
 *   lmb4wi67pavbdlfp4buoulzluadwnysckpcjd33cozxr6fea2v6a
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*aes128_ctr64_fn)(
    uint8_t out[64], const uint8_t pt[64], uint64_t n, const uint8_t kiv[32], uint64_t kivn);

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static aes128_ctr64_fn load_jit(const char *path, size_t entry_off) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *tmp = (uint8_t *)malloc((size_t)(sz > 0 ? sz : 1));
    if (!tmp) { perror("malloc"); exit(2); }
    if (sz > 0 && fread(tmp, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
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
    return (aes128_ctr64_fn)((uint8_t *)mem + entry_off);
}
#else
extern void ode_lmb4wi67pavbdlfp4buoulzluadwnysckpcjd33cozxr6fea2v6a(
    uint8_t out[64], const uint8_t pt[64], uint64_t n, const uint8_t kiv[32], uint64_t kivn);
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

static void ref_aes128_ctr64(uint8_t out[64], const uint8_t pt[64], const uint8_t kiv[32]) {
    uint8_t rk[176];
    ref_expand_key(rk, kiv);
    uint32_t ctr0 = ((uint32_t)kiv[28] << 24) | ((uint32_t)kiv[29] << 16)
                  | ((uint32_t)kiv[30] << 8)  | (uint32_t)kiv[31];
    for (uint32_t blk = 0; blk < 4; blk++) {
        uint8_t cb[16], ks[16];
        memcpy(cb, kiv + 16, 12);
        uint32_t nc = ctr0 + blk;
        cb[12] = (uint8_t)(nc >> 24);
        cb[13] = (uint8_t)(nc >> 16);
        cb[14] = (uint8_t)(nc >> 8);
        cb[15] = (uint8_t)(nc);
        ref_aes128_block(ks, cb, rk);
        for (int i = 0; i < 16; i++) out[16 * blk + i] = (uint8_t)(pt[16 * blk + i] ^ ks[i]);
    }
}

static int run_vec(aes128_ctr64_fn fn, const char *label, const uint8_t pt[64], const uint8_t kiv[32], const uint8_t *expect) {
    uint8_t got[64], want[64];
    ref_aes128_ctr64(want, pt, kiv);
    if (expect && memcmp(want, expect, 64) != 0) {
        fprintf(stderr, "INTERNAL REF MISMATCH on %s\n", label);
        return 1;
    }
    memset(got, 0xA5, sizeof(got));
    fn(got, pt, 64, kiv, 32);
    if (memcmp(got, want, 64) != 0) {
        fprintf(stderr, "FAIL %s:\n  got : ", label);
        for (int i = 0; i < 64; i++) fprintf(stderr, "%02x", got[i]);
        fprintf(stderr, "\n  want: ");
        for (int i = 0; i < 64; i++) fprintf(stderr, "%02x", want[i]);
        fprintf(stderr, "\n");
        return 1;
    }
    return 0;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 3) { fprintf(stderr, "usage: %s <text.bin> <entry_off>\n", argv[0]); return 2; }
    aes128_ctr64_fn fn = load_jit(argv[1], (size_t)strtoull(argv[2], NULL, 0));
#else
    (void)argc; (void)argv;
    aes128_ctr64_fn fn = ode_lmb4wi67pavbdlfp4buoulzluadwnysckpcjd33cozxr6fea2v6a;
#endif
    int fails = 0, total = 0;

    /* 1. NIST SP 800-38A Appendix F.5.1 (CTR-AES128.Encrypt, all 4 blocks = 64 bytes) */
    const uint8_t nist_kiv[32] = {
        0x2b,0x7e,0x15,0x16,0x28,0xae,0xd2,0xa6,0xab,0xf7,0x15,0x88,0x09,0xcf,0x4f,0x3c,
        0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xf6,0xf7,0xf8,0xf9,0xfa,0xfb,0xfc,0xfd,0xfe,0xff
    };
    const uint8_t nist_pt[64] = {
        0x6b,0xc1,0xbe,0xe2,0x2e,0x40,0x9f,0x96,0xe9,0x3d,0x7e,0x11,0x73,0x93,0x17,0x2a,
        0xae,0x2d,0x8a,0x57,0x1e,0x03,0xac,0x9c,0x9e,0xb7,0x6f,0xac,0x45,0xaf,0x8e,0x51,
        0x30,0xc8,0x1c,0x46,0xa3,0x5c,0xe4,0x11,0xe5,0xfb,0xc1,0x19,0x1a,0x0a,0x52,0xef,
        0xf6,0x9f,0x24,0x45,0xdf,0x4f,0x9b,0x17,0xad,0x2b,0x41,0x7b,0xe6,0x6c,0x37,0x10
    };
    const uint8_t nist_ct[64] = {
        0x87,0x4d,0x61,0x91,0xb6,0x20,0xe3,0x26,0x1b,0xef,0x68,0x64,0x99,0x0d,0xb6,0xce,
        0x98,0x06,0xf6,0x6b,0x79,0x70,0xfd,0xff,0x86,0x17,0x18,0x7b,0xb9,0xff,0xfd,0xff,
        0x5a,0xe4,0xdf,0x3e,0xdb,0xd5,0xd3,0x5e,0x5b,0x4f,0x09,0x02,0x0d,0xb0,0x3e,0xab,
        0x1e,0x03,0x1d,0xda,0x2f,0xbe,0x03,0xd1,0x79,0x21,0x70,0xa0,0xf3,0x00,0x9c,0xee
    };
    fails += run_vec(fn, "NIST SP 800-38A F.5.1", nist_pt, nist_kiv, nist_ct); total++;

    /* 2. Big-endian 32-bit counter wraparound across 0xFFFFFFFF -> 0x00000000 */
    uint8_t wrap_kiv[32];
    memcpy(wrap_kiv, nist_kiv, 32);
    wrap_kiv[28] = 0xff; wrap_kiv[29] = 0xff; wrap_kiv[30] = 0xff; wrap_kiv[31] = 0xfe;
    fails += run_vec(fn, "ctr32 wraparound", nist_pt, wrap_kiv, NULL); total++;

    /* 3. All-zero and all-0xFF edge cases */
    uint8_t z_pt[64], z_kiv[32], f_pt[64], f_kiv[32];
    memset(z_pt, 0, sizeof(z_pt)); memset(z_kiv, 0, sizeof(z_kiv));
    memset(f_pt, 0xff, sizeof(f_pt)); memset(f_kiv, 0xff, sizeof(f_kiv));
    fails += run_vec(fn, "all-zero", z_pt, z_kiv, NULL); total++;
    fails += run_vec(fn, "all-0xFF", f_pt, f_kiv, NULL); total++;

    /* 4. 32 deterministic pseudo-random 64-byte vectors */
    uint64_t rng = 0x51a7c0ffee123456ULL;
    for (int t = 0; t < 32; t++) {
        uint8_t pt[64], kiv[32];
        for (int i = 0; i < 64; i++) pt[i] = (uint8_t)xorshift64(&rng);
        for (int i = 0; i < 32; i++) kiv[i] = (uint8_t)xorshift64(&rng);
        char lbl[32];
        snprintf(lbl, sizeof(lbl), "rand_%d", t);
        fails += run_vec(fn, lbl, pt, kiv, NULL); total++;
    }

    if (fails == 0) {
        printf("NATIVE_PASS %d/%d\n", total, total);
        return 0;
    }
    fprintf(stderr, "NATIVE_FAIL %d/%d failed\n", fails, total);
    return 1;
}
