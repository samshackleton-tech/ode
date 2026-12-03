/* Real-silicon correctness harness for `sha512_hash` (FIPS 180-4 SHA-512
 * constant-time variable-length hash, 0..1024 bytes).
 * Contract ID (identical on x86_64 and arm64):
 *   kkbh2tbjil6zucsdb5h7i3lv2jeyi5i3obinmcu46urupgot2h7a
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

typedef void (*sha512_fn)(uint8_t out[64], const uint8_t *msg, uint64_t mn);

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
static void *g_jit_mem = NULL;
static size_t g_jit_map_sz = 0;
static sha512_fn load_jit(const char *path, const char *entry_str) {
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
        fprintf(stderr, "MAP_JIT write protect not supported\n");
        free(tmp);
        exit(2);
    }
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); free(tmp); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, bsz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, map_sz);
#else
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); free(tmp); exit(2); }
    memcpy(mem, tmp, bsz);
    if (mprotect(mem, map_sz, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect");
        munmap(mem, map_sz);
        free(tmp);
        exit(2);
    }
    __builtin___clear_cache((char *)mem, (char *)mem + bsz);
#endif
    free(tmp);
    g_jit_mem = mem;
    g_jit_map_sz = map_sz;
    return (sha512_fn)((uint8_t *)mem + entry_off);
}
#else
extern void ode_kkbh2tbjil6zucsdb5h7i3lv2jeyi5i3obinmcu46urupgot2h7a(
    uint8_t out[64], const uint8_t *msg, uint64_t mn);
#endif

/* Independent UB-free C FIPS 180-4 SHA-512 reference oracle. */
static const uint64_t REF_K[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

static uint64_t ror64(uint64_t x, unsigned r) {
    return (x >> r) | (x << (64u - r));
}

static void ref_sha512(uint8_t out[64], const uint8_t *msg, size_t mn) {
    uint64_t h[8] = {
        0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL, 0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
        0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL, 0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
    };
    size_t nb = (mn + 144u) / 128u;
    size_t total = nb * 128u;
    uint64_t bit_len = (uint64_t)mn * 8ULL;

    for (size_t b = 0; b < nb; b++) {
        uint8_t blk[128];
        for (size_t i = 0; i < 128u; i++) {
            size_t pos = b * 128u + i;
            if (pos < mn) blk[i] = msg[pos];
            else if (pos == mn) blk[i] = 0x80u;
            else if (pos >= total - 8u) {
                unsigned j = (unsigned)(pos - (total - 8u));
                blk[i] = (uint8_t)((bit_len >> (56u - 8u * j)) & 0xFFu);
            } else blk[i] = 0u;
        }
        uint64_t w[80];
        for (int t = 0; t < 16; t++) {
            w[t] = ((uint64_t)blk[t * 8 + 0] << 56) | ((uint64_t)blk[t * 8 + 1] << 48)
                 | ((uint64_t)blk[t * 8 + 2] << 40) | ((uint64_t)blk[t * 8 + 3] << 32)
                 | ((uint64_t)blk[t * 8 + 4] << 24) | ((uint64_t)blk[t * 8 + 5] << 16)
                 | ((uint64_t)blk[t * 8 + 6] << 8)  | ((uint64_t)blk[t * 8 + 7]);
        }
        for (int t = 16; t < 80; t++) {
            uint64_t s0 = ror64(w[t - 15], 1) ^ ror64(w[t - 15], 8) ^ (w[t - 15] >> 7);
            uint64_t s1 = ror64(w[t - 2], 19) ^ ror64(w[t - 2], 61) ^ (w[t - 2] >> 6);
            w[t] = s1 + w[t - 7] + s0 + w[t - 16];
        }
        uint64_t a = h[0], b_ = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int t = 0; t < 80; t++) {
            uint64_t bs1 = ror64(e, 14) ^ ror64(e, 18) ^ ror64(e, 41);
            uint64_t ch = (e & f) ^ ((~e) & g);
            uint64_t t1 = hh + bs1 + ch + REF_K[t] + w[t];
            uint64_t bs0 = ror64(a, 28) ^ ror64(a, 34) ^ ror64(a, 39);
            uint64_t maj = (a & b_) ^ (a & c) ^ (b_ & c);
            uint64_t t2 = bs0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b_; b_ = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b_; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            out[i * 8 + j] = (uint8_t)((h[i] >> (56u - 8u * (unsigned)j)) & 0xFFu);
        }
    }
}

static int parse_hex(const char *hex, uint8_t *dst, size_t n) {
    if (!hex || strlen(hex) != 2u * n) return 0;
    for (size_t i = 0; i < n; i++) {
        unsigned v = 0;
        for (int k = 0; k < 2; k++) {
            char c = hex[2 * i + (size_t)k];
            unsigned d;
            if (c >= '0' && c <= '9') d = (unsigned)(c - '0');
            else if (c >= 'a' && c <= 'f') d = (unsigned)(c - 'a' + 10);
            else if (c >= 'A' && c <= 'F') d = (unsigned)(c - 'A' + 10);
            else return 0;
            v = (v << 4) | d;
        }
        dst[i] = (uint8_t)v;
    }
    return 1;
}

static int run_case(sha512_fn fn, const char *label, const uint8_t *msg, size_t mn, const char *want_hex) {
    if (mn > 1024u) {
        fprintf(stderr, "INVALID LENGTH mn=%zu (>1024) on %s\n", mn, label);
        return 0;
    }
    uint8_t out_guard[16 + 64 + 16];
    uint8_t msg_guard[16 + 1024 + 16];
    uint8_t msg_snap[16 + 1024 + 16];
    uint8_t want[64];
    memset(out_guard, 0x5A, sizeof(out_guard));
    memset(msg_guard, 0xA5, sizeof(msg_guard));
    if (mn > 0) memcpy(msg_guard + 16, msg, mn);
    memcpy(msg_snap, msg_guard, sizeof(msg_guard));
    ref_sha512(want, msg, mn);
    if (want_hex) {
        uint8_t kat[64];
        if (!parse_hex(want_hex, kat, 64) || memcmp(kat, want, 64) != 0) {
            fprintf(stderr, "INTERNAL ORACLE MISMATCH on %s\n", label);
            return 0;
        }
    }
    fn(out_guard + 16, msg_guard + 16, (uint64_t)mn);
    for (int i = 0; i < 16; i++) {
        if (out_guard[i] != 0x5A || out_guard[16 + 64 + i] != 0x5A) {
            fprintf(stderr, "OUT CANARY CORRUPTED on %s\n", label);
            return 0;
        }
    }
    if (memcmp(msg_guard, msg_snap, sizeof(msg_guard)) != 0) {
        fprintf(stderr, "INPUT BUFFER OR GUARD CORRUPTED on %s\n", label);
        return 0;
    }
    if (memcmp(out_guard + 16, want, 64) != 0) {
        fprintf(stderr, "MISMATCH on %s (mn=%zu)\n  got : ", label, mn);
        for (int i = 0; i < 16; i++) fprintf(stderr, "%02x", out_guard[16 + i]);
        fprintf(stderr, "...\n  want: ");
        for (int i = 0; i < 16; i++) fprintf(stderr, "%02x", want[i]);
        fprintf(stderr, "...\n");
        return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc != 3) {
        fprintf(stderr, "usage: %s <text.bin> <entry_off>\n", argv[0]);
        return 2;
    }
    sha512_fn fn = load_jit(argv[1], argv[2]);
#else
    (void)argc;
    (void)argv;
    sha512_fn fn = ode_kkbh2tbjil6zucsdb5h7i3lv2jeyi5i3obinmcu46urupgot2h7a;
#endif
    int passed = 0, total = 0;

    /* 1. Official NIST FIPS 180-4 / CAVP Known-Answer Vectors */
    total++;
    passed += run_case(
        fn, "nist_empty", (const uint8_t *)"", 0,
        "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
        "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e");

    total++;
    passed += run_case(
        fn, "nist_abc", (const uint8_t *)"abc", 3,
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
        "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f");

    const char *nist_112 =
        "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
    total++;
    passed += run_case(
        fn, "nist_112_twoblock", (const uint8_t *)nist_112, 112,
        "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
        "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909");

    /* 2. Full padding/block/word boundary sweep (35 lengths, 0..1024 B) */
    const size_t lens[] = {
        0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 64,
        110, 111, 112, 113, 126, 127, 128, 129,
        238, 239, 240, 241, 255, 256, 383, 384,
        511, 512, 640, 768, 896, 1023, 1024
    };
    uint8_t buf[1024];
    uint64_t rng = 0x512512512512512ULL;
    for (size_t k = 0; k < sizeof(lens) / sizeof(lens[0]); k++) {
        size_t n = lens[k];
        for (size_t i = 0; i < n; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            buf[i] = (uint8_t)(rng >> 56);
        }
        char lbl[48];
        snprintf(lbl, sizeof(lbl), "sweep_len_%zu", n);
        total++;
        passed += run_case(fn, lbl, buf, n, NULL);
    }

    /* 3. Extremal all-zero and all-0xFF 111/112/1024-byte payloads */
    memset(buf, 0x00, sizeof(buf));
    total++; passed += run_case(fn, "all_zero_111", buf, 111, NULL);
    total++; passed += run_case(fn, "all_zero_1024", buf, 1024, NULL);
    memset(buf, 0xFF, sizeof(buf));
    total++; passed += run_case(fn, "all_ff_112", buf, 112, NULL);
    total++; passed += run_case(fn, "all_ff_1024", buf, 1024, NULL);

#ifdef NATIVE_JIT_BIN
    if (g_jit_mem) munmap(g_jit_mem, g_jit_map_sz);
#endif
    if (passed != total) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", passed, total);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", passed, total);
    return 0;
}
