/* Real-silicon correctness + optional throughput harness for `ct_base32_decode`.
 * Contract ID (identical on x86_64 and arm64):
 *   grcxet6ff7ld26fzbd7x2ckl3hfcn4bqp3piwsu4rbhatbzklr2a
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t (*ct_b32_fn)(uint8_t out[100], const uint8_t src[160], uint64_t n);

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static ct_b32_fn load_jit(const char *path, size_t entry_off) {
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
    return (ct_b32_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_grcxet6ff7ld26fzbd7x2ckl3hfcn4bqp3piwsu4rbhatbzklr2a(
    uint8_t out[100], const uint8_t src[160], uint64_t n);
#endif

static const char B32_ALPHABET[33] = "abcdefghijklmnopqrstuvwxyz234567";

static uint32_t ref_b32_dec(uint8_t c) {
    if (c >= 97 && c <= 122) return (uint32_t)(c - 65);
    if (c >= 50 && c <= 55) return (uint32_t)(c + 8);
    return 0;
}

static uint64_t ref_ct_base32_decode(uint8_t out[100], const uint8_t src[160]) {
    uint64_t ok = 1;
    for (int g = 0; g < 20; g++) {
        uint32_t v[8];
        for (int k = 0; k < 8; k++) {
            uint32_t d = ref_b32_dec(src[8 * g + k]);
            if (d < 32) ok = 0;
            v[k] = d & 31U;
        }
        out[5 * g + 0] = (uint8_t)((v[0] << 3) | (v[1] >> 2));
        out[5 * g + 1] = (uint8_t)(((v[1] & 3U) << 6) | (v[2] << 1) | (v[3] >> 4));
        out[5 * g + 2] = (uint8_t)(((v[3] & 15U) << 4) | (v[4] >> 1));
        out[5 * g + 3] = (uint8_t)(((v[4] & 1U) << 7) | (v[5] << 2) | (v[6] >> 3));
        out[5 * g + 4] = (uint8_t)(((v[6] & 7U) << 5) | v[7]);
    }
    return ok;
}

static int run_case(ct_b32_fn fn, const char *label, const uint8_t src[160]) {
    uint8_t got[100], want[100];
    memset(got, 0xCC, sizeof(got));
    memset(want, 0x55, sizeof(want));
    uint64_t r_want = ref_ct_base32_decode(want, src);
    uint64_t r_got = fn(got, src, 160);
    if (r_got != r_want || memcmp(got, want, 100) != 0) {
        fprintf(stderr, "FAIL %s: ret got=%llu want=%llu\n",
                label, (unsigned long long)r_got, (unsigned long long)r_want);
        for (int i = 0; i < 100; i++) {
            if (got[i] != want[i]) {
                fprintf(stderr, "  first diff byte %d: got=0x%02x want=0x%02x\n", i, got[i], want[i]);
                break;
            }
        }
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    size_t entry_off = (argc >= 3) ? (size_t)strtoull(argv[2], NULL, 0) : 0;
    ct_b32_fn fn = load_jit(argv[1], entry_off);
#else
    (void)argc; (void)argv;
    ct_b32_fn fn = ode_grcxet6ff7ld26fzbd7x2ckl3hfcn4bqp3piwsu4rbhatbzklr2a;
#endif
    int total = 0, failed = 0;
    uint8_t src[160];

    /* 1. All-same valid alphabet characters (all 32 valid chars) */
    for (int a = 0; a < 32; a++) {
        memset(src, (uint8_t)B32_ALPHABET[a], 160);
        failed += run_case(fn, "all-same", src); total++;
    }

    /* 2. Exhaustive single-byte sweep across all 256 byte values at varying positions */
    for (int b = 0; b < 256; b++) {
        for (int i = 0; i < 160; i++) src[i] = (uint8_t)B32_ALPHABET[(i + b) & 31];
        src[b % 160] = (uint8_t)b;
        failed += run_case(fn, "byte-sweep", src); total++;
    }

    /* 3. Random valid and mixed blocks (PRNG) */
    uint64_t rng = 0x517cc1b727220a95ULL;
    for (int t = 0; t < 64; t++) {
        for (int i = 0; i < 160; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            if (t < 32) src[i] = (uint8_t)B32_ALPHABET[(rng >> 32) & 31];
            else src[i] = (uint8_t)((rng >> 24) & 255);
        }
        failed += run_case(fn, "prng", src); total++;
    }

    /* 4. Boundary invalid chars ('A', 'Z', '0', '1', '8', '9', '=', '`', '{') */
    const uint8_t bads[9] = {'A', 'Z', '0', '1', '8', '9', '=', '`', '{'};
    for (int k = 0; k < 9; k++) {
        memset(src, 'm', 160);
        src[0] = bads[k];
        failed += run_case(fn, "bad-first", src); total++;
        memset(src, 'm', 160);
        src[159] = bads[k];
        failed += run_case(fn, "bad-last", src); total++;
    }

    if (failed != 0) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", failed, total);
        return 1;
    }

#ifdef NATIVE_BENCH
    for (int i = 0; i < 160; i++) src[i] = (uint8_t)B32_ALPHABET[(i * 7 + 3) & 31];
    uint8_t out[100];
    volatile uint64_t sink = 0;
    for (int w = 0; w < 50000; w++) sink ^= fn(out, src, 160);
    double best_ns = 1e18;
    const int ITERS = 1000000;
    for (int trial = 0; trial < 9; trial++) {
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        uint64_t acc = 0;
        for (int it = 0; it < ITERS; it++) {
            acc ^= fn(out, src, 160);
            src[0] = (uint8_t)B32_ALPHABET[(it + (int)acc) & 31];
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        sink ^= acc ^ out[0];
        double ns = ((double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec)) / (double)ITERS;
        if (ns < best_ns) best_ns = ns;
    }
    double gib_s = (160.0 / best_ns) * 1e9 / (1024.0 * 1024.0 * 1024.0);
    printf("NATIVE_BENCH %.2f ns/160B (%.3f GiB/s) sink=%llu\n",
           best_ns, gib_s, (unsigned long long)sink);
#endif
    printf("NATIVE_PASS %d/%d\n", total, total);
    return 0;
}
