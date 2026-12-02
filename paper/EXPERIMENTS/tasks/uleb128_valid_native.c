/* Real-silicon correctness + optional throughput harness for `uleb128_valid`.
 * Contract ID (identical on x86_64 and arm64):
 *   5uufi3z5fqrlvy4qdmjn4xhigh2tcjqvqh7z53plubqm2itsfuba
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t (*uleb_fn)(const uint8_t *buf, uint64_t n);

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static uleb_fn load_jit(const char *path, size_t entry_off) {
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
    return (uleb_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_5uufi3z5fqrlvy4qdmjn4xhigh2tcjqvqh7z53plubqm2itsfuba(
    const uint8_t *buf, uint64_t n);
#endif

static uint64_t ref_uleb128_valid(const uint8_t *buf, uint64_t n) {
    uint64_t pos = 0, acc = 0;
    while (pos < n) {
        if (buf[pos] < 128) {
            pos += 1;
        } else if (pos + 1 < n && buf[pos + 1] < 128) {
            if (buf[pos + 1] == 0) return 0;
            pos += 2;
        } else if (pos + 2 < n && buf[pos + 2] < 128) {
            if (buf[pos + 2] == 0) return 0;
            pos += 3;
        } else if (pos + 3 < n && buf[pos + 3] < 128) {
            if (buf[pos + 3] == 0) return 0;
            pos += 4;
        } else if (pos + 4 < n && buf[pos + 4] >= 1 && buf[pos + 4] <= 15) {
            pos += 5;
        } else {
            return 0;
        }
        acc += 1;
    }
    return acc + 1;
}

static size_t encode_uleb32(uint32_t v, uint8_t out[5]) {
    size_t k = 0;
    do {
        uint8_t b = (uint8_t)(v & 0x7FU);
        v >>= 7;
        if (v != 0) b |= 0x80U;
        out[k++] = b;
    } while (v != 0);
    return k;
}

static int run_case(uleb_fn fn, const char *label, const uint8_t *buf, size_t n) {
    uint64_t want = ref_uleb128_valid(buf, (uint64_t)n);
    uint64_t got = fn(buf, (uint64_t)n);
    if (got != want) {
        fprintf(stderr, "FAIL %s (n=%zu): got=%llu want=%llu\n",
                label, n, (unsigned long long)got, (unsigned long long)want);
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    size_t entry_off = (argc >= 3) ? (size_t)strtoull(argv[2], NULL, 0) : 0;
    uleb_fn fn = load_jit(argv[1], entry_off);
#else
    (void)argc; (void)argv;
    uleb_fn fn = ode_5uufi3z5fqrlvy4qdmjn4xhigh2tcjqvqh7z53plubqm2itsfuba;
#endif
    int total = 0, failed = 0;
    uint8_t buf[1024];

    /* 1. Empty stream -> 1 */
    failed += run_case(fn, "empty", buf, 0); total++;

    /* 2. All 256 single-byte streams */
    for (int b = 0; b < 256; b++) {
        buf[0] = (uint8_t)b;
        failed += run_case(fn, "1byte", buf, 1); total++;
    }

    /* 3. Boundary canonical values (0, 1, 127, 128, 16383, 16384, 2^21-1, 2^21, 2^28-1, 2^28, 2^32-1) */
    const uint32_t vals[] = {
        0, 1, 127, 128, 129, 255, 16383, 16384,
        (1U << 21) - 1, 1U << 21, (1U << 28) - 1, 1U << 28, 0xFFFFFFFFU
    };
    size_t n_vals = sizeof(vals) / sizeof(vals[0]);
    size_t pos = 0;
    for (size_t i = 0; i < n_vals; i++) {
        uint8_t enc[5];
        size_t m = encode_uleb32(vals[i], enc);
        failed += run_case(fn, "single-boundary", enc, m); total++;
        memcpy(buf + pos, enc, m);
        pos += m;
    }
    failed += run_case(fn, "all-boundaries", buf, pos); total++;

    /* 4. Overlong 2/3/4/5-byte encodings (trailing 0x00) */
    const uint8_t ov2[2] = {0x80, 0x00};
    const uint8_t ov3[3] = {0x81, 0x80, 0x00};
    const uint8_t ov4[4] = {0xFF, 0x80, 0x80, 0x00};
    const uint8_t ov5[5] = {0x80, 0x80, 0x80, 0x80, 0x00};
    failed += run_case(fn, "overlong-2", ov2, 2); total++;
    failed += run_case(fn, "overlong-3", ov3, 3); total++;
    failed += run_case(fn, "overlong-4", ov4, 4); total++;
    failed += run_case(fn, "overlong-5", ov5, 5); total++;

    /* 5. 5th-byte sweep (0..255): 1..15 valid, 0 and 16..255 invalid */
    for (int b4 = 0; b4 < 256; b4++) {
        uint8_t seq[5] = {0x80, 0x80, 0x80, 0x80, (uint8_t)b4};
        failed += run_case(fn, "byte5-sweep", seq, 5); total++;
    }

    /* 6. Truncated 1/2/3/4-byte continuation sequences + 6-byte overflow */
    const uint8_t tr1[1] = {0x80};
    const uint8_t tr2[2] = {0x80, 0x81};
    const uint8_t tr3[3] = {0x80, 0x81, 0x82};
    const uint8_t tr4[4] = {0x80, 0x81, 0x82, 0x83};
    const uint8_t six[6] = {0x80, 0x80, 0x80, 0x80, 0x80, 0x01};
    failed += run_case(fn, "trunc-1", tr1, 1); total++;
    failed += run_case(fn, "trunc-2", tr2, 2); total++;
    failed += run_case(fn, "trunc-3", tr3, 3); total++;
    failed += run_case(fn, "trunc-4", tr4, 4); total++;
    failed += run_case(fn, "six-bytes", six, 6); total++;

    /* 7. Random valid and corrupted streams */
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    for (int t = 0; t < 128; t++) {
        size_t len = 0;
        int count = (t % 30) + 1;
        for (int k = 0; k < count && len + 5 <= sizeof(buf); k++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            uint32_t v = (uint32_t)(rng >> (32 + (k % 5) * 6));
            len += encode_uleb32(v, buf + len);
        }
        failed += run_case(fn, "prng-valid", buf, len); total++;
        if (len > 0) {
            size_t flip = (size_t)(rng % len);
            buf[flip] ^= 0x80U;
            failed += run_case(fn, "prng-mut", buf, len); total++;
        }
    }

    if (failed != 0) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", failed, total);
        return 1;
    }

#ifdef NATIVE_BENCH
    size_t blen = 0;
    for (int k = 0; k < 20; k++) blen += encode_uleb32((uint32_t)(k * 16387 + 13), buf + blen);
    volatile uint64_t sink = 0;
    for (int w = 0; w < 50000; w++) sink ^= fn(buf, (uint64_t)blen);
    double best_ns = 1e18;
    const int ITERS = 1000000;
    for (int trial = 0; trial < 9; trial++) {
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        uint64_t acc = 0;
        for (int it = 0; it < ITERS; it++) acc ^= fn(buf, (uint64_t)blen);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        sink ^= acc;
        double ns = ((double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec)) / (double)ITERS;
        if (ns < best_ns) best_ns = ns;
    }
    printf("NATIVE_BENCH %.2f ns/call sink=%llu\n", best_ns, (unsigned long long)sink);
#endif
    printf("NATIVE_PASS %d/%d\n", total, total);
    return 0;
}
