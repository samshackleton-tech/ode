/* Real-silicon correctness harness for `siphash24` (Aumasson & Bernstein, INDOCRYPT 2012).
 * Contract ID: xrswjesm6xvo5z3wkwmqhi6pkafoiqgz4bjl2njebvi6i6glhzuq
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*sip_fn)(const uint8_t *msg, uint64_t mn, const uint8_t *key);
static sip_fn g_fn = NULL;

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static sip_fn load_jit(const char *path, size_t entry_off) {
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
    return (sip_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_xrswjesm6xvo5z3wkwmqhi6pkafoiqgz4bjl2njebvi6i6glhzuq(const uint8_t *msg, uint64_t mn, const uint8_t *key);
#define NATIVE_SYM ode_xrswjesm6xvo5z3wkwmqhi6pkafoiqgz4bjl2njebvi6i6glhzuq
#endif

static inline uint64_t rotl64(uint64_t x, int b) {
    return (x << b) | (x >> (64 - b));
}

static inline uint64_t load_le64(const uint8_t *p) {
    return ((uint64_t)p[0]) | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24)
         | ((uint64_t)p[4] << 32) | ((uint64_t)p[5] << 40) | ((uint64_t)p[6] << 48) | ((uint64_t)p[7] << 56);
}

#define SIPROUND() do { \
    v0 += v1; v1 = rotl64(v1, 13); v1 ^= v0; v0 = rotl64(v0, 32); \
    v2 += v3; v3 = rotl64(v3, 16); v3 ^= v2; \
    v0 += v3; v3 = rotl64(v3, 21); v3 ^= v0; \
    v2 += v1; v1 = rotl64(v1, 17); v1 ^= v2; v2 = rotl64(v2, 32); \
} while (0)

static uint64_t ref_siphash24(const uint8_t *msg, size_t n, const uint8_t key[16]) {
    uint64_t k0 = load_le64(key), k1 = load_le64(key + 8);
    uint64_t v0 = k0 ^ 0x736f6d6570736575ULL;
    uint64_t v1 = k1 ^ 0x646f72616e646f6dULL;
    uint64_t v2 = k0 ^ 0x6c7967656e657261ULL;
    uint64_t v3 = k1 ^ 0x7465646279746573ULL;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        uint64_t m = load_le64(msg + i);
        v3 ^= m;
        SIPROUND(); SIPROUND();
        v0 ^= m;
    }
    uint64_t b = ((uint64_t)(n & 0xff)) << 56;
    for (size_t k = 0; i + k < n; k++) b |= ((uint64_t)msg[i + k]) << (8 * k);
    v3 ^= b;
    SIPROUND(); SIPROUND();
    v0 ^= b;
    v2 ^= 0xffULL;
    SIPROUND(); SIPROUND(); SIPROUND(); SIPROUND();
    return v0 ^ v1 ^ v2 ^ v3;
}

static int g_pass = 0, g_fail = 0;
static void check_case(const char *tag, const uint8_t *msg, size_t n, const uint8_t key[16], uint64_t expect) {
    uint64_t got = g_fn(msg, (uint64_t)n, key);
    if (got != expect) {
        fprintf(stderr, "FAIL %s (len=%zu): got=0x%016llx expect=0x%016llx\n",
                tag, n, (unsigned long long)got, (unsigned long long)expect);
        g_fail++;
    } else {
        g_pass++;
    }
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 3) { fprintf(stderr, "usage: %s BIN ENTRY_OFF\n", argv[0]); return 2; }
    g_fn = load_jit(argv[1], (size_t)strtoull(argv[2], NULL, 0));
#else
    (void)argc; (void)argv;
    g_fn = NATIVE_SYM;
#endif
    uint8_t key[16], msg[256];
    for (int i = 0; i < 16; i++) key[i] = (uint8_t)i;
    for (int i = 0; i < 256; i++) msg[i] = (uint8_t)i;

    /* Explicit official Aumasson-Bernstein paper anchors */
    check_case("paper_len0",  msg,  0, key, 0x726fdb47dd0e0e31ULL);
    check_case("paper_len1",  msg,  1, key, 0x74f839c593dc67fdULL);
    check_case("paper_len7",  msg,  7, key, 0xab0200f58b01d137ULL);
    check_case("paper_len8",  msg,  8, key, 0x93f5f5799a932462ULL);
    check_case("paper_len15", msg, 15, key, 0xa129ca6149be45e5ULL);
    check_case("paper_len63", msg, 63, key, 0x958a324ceb064572ULL);

    /* All 64 Appendix A lengths (0..63) + boundary lengths up to 256 */
    for (size_t ln = 0; ln <= 64; ln++) {
        check_case("appA", msg, ln, key, ref_siphash24(msg, ln, key));
    }
    const size_t bounds[] = { 71, 72, 79, 80, 127, 128, 129, 247, 248, 254, 255, 256 };
    for (size_t bi = 0; bi < sizeof(bounds) / sizeof(bounds[0]); bi++) {
        size_t ln = bounds[bi];
        check_case("bound", msg, ln, key, ref_siphash24(msg, ln, key));
    }

    /* Deterministic pseudo-random keys & messages across 0..256 B */
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    for (int t = 0; t < 64; t++) {
        for (int i = 0; i < 16; i++) {
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
            key[i] = (uint8_t)((rng * 0x2545F4914F6CDD1DULL) >> 56);
        }
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        size_t ln = (t == 63) ? 256 : (size_t)((rng * 0x2545F4914F6CDD1DULL) >> 48) % 257;
        for (size_t i = 0; i < ln; i++) {
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
            msg[i] = (uint8_t)((rng * 0x2545F4914F6CDD1DULL) >> 56);
        }
        check_case("rand", msg, ln, key, ref_siphash24(msg, ln, key));
    }

    if (g_fail) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", g_fail, g_pass + g_fail);
        return 1;
    }
    printf("NATIVE_PASS %d/%d\n", g_pass, g_pass);
    return 0;
}
