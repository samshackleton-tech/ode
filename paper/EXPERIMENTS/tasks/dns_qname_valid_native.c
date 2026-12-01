/* Real-silicon correctness + optional throughput harness for `dns_qname_valid`.
 * Contract ID (identical on x86_64 and arm64):
 *   je535uml3mwqyan2iby4l5wfnjtwb63nr3dnhttnzvzmm2uco6fq
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t (*dns_fn)(const uint8_t *buf, uint64_t n);
static dns_fn g_fn = NULL;

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static dns_fn load_jit(const char *path, size_t entry_off) {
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
    return (dns_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_je535uml3mwqyan2iby4l5wfnjtwb63nr3dnhttnzvzmm2uco6fq(
    const uint8_t *buf, uint64_t n);
#endif

static int ref_is_alnum(uint8_t c) {
    return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

static uint64_t ref_dns_qname_valid(const uint8_t *buf, uint64_t n) {
    if (n < 3 || n > 255) return 0;
    uint64_t pos = 0, labels = 0;
    while (pos < n) {
        uint8_t lab = buf[pos];
        if (lab == 0) {
            return (pos + 1 == n && labels >= 1) ? labels : 0;
        }
        if (lab > 63 || pos + 1 + (uint64_t)lab >= n) return 0;
        for (uint64_t k = 0; k < lab; k++) {
            uint8_t c = buf[pos + 1 + k];
            if ((k == 0 || k + 1 == lab) ? !ref_is_alnum(c) : (!ref_is_alnum(c) && c != '-')) {
                return 0;
            }
        }
        pos += 1 + (uint64_t)lab;
        labels++;
    }
    return 0;
}

static uint64_t rng = 0x243f6a8885a308d3ULL;
static uint64_t xorshift(void) {
    uint64_t x = rng;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng = x;
    return x;
}

#ifdef NATIVE_BENCH
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

#if defined(__x86_64__)
static inline uint64_t rdtsc_now(void) {
    uint32_t lo, hi;
    __asm__ __volatile__("rdtsc" : "=a"(lo), "=d"(hi));
    return ((uint64_t)hi << 32) | lo;
}
#endif
#endif

static int total = 0;
static void check(const char *lbl, const uint8_t *buf, uint64_t n) {
    uint64_t got = g_fn(buf, n);
    uint64_t exp = ref_dns_qname_valid(buf, n);
    total++;
    if (got != exp) {
        fprintf(stderr, "FAIL %s (n=%llu): got=%llu exp=%llu\n",
                lbl, (unsigned long long)n, (unsigned long long)got, (unsigned long long)exp);
        exit(1);
    }
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s BIN [ENTRY_OFF]\n", argv[0]); return 2; }
    size_t eoff = (argc >= 3) ? (size_t)strtoull(argv[2], NULL, 0) : 0;
    g_fn = load_jit(argv[1], eoff);
#else
    (void)argc; (void)argv;
    g_fn = ode_je535uml3mwqyan2iby4l5wfnjtwb63nr3dnhttnzvzmm2uco6fq;
#endif

    uint8_t buf[300];
    memset(buf, 0, sizeof(buf));

    // 1. Short & boundary lengths: 0, 1, 2, 3, 255, 256
    check("empty", buf, 0);
    check("bare_root", buf, 1);
    buf[0] = 0; buf[1] = 0;
    check("two_zeros", buf, 2);
    buf[0] = 1; buf[1] = 'a'; buf[2] = 0;
    check("min_valid_1a0", buf, 3);
    check("min_missing_root", buf, 2);
    buf[3] = 0;
    check("trailing_zero", buf, 4);
    buf[3] = 1; buf[4] = 'b'; buf[5] = 0;
    check("trailing_label_after_root", buf, 6);

    // 2. Max valid 255-byte name (127 single-char labels + root 0) and 256-byte rejection
    for (int i = 0; i < 127; i++) {
        buf[2 * i] = 1;
        buf[2 * i + 1] = (uint8_t)('a' + (i % 26));
    }
    buf[254] = 0;
    check("max_255_127_labels", buf, 255);
    buf[254] = 1; buf[255] = 'z'; buf[256] = 0;
    check("over_255_reject", buf, 257);
    buf[255] = 0;
    check("exact_256_reject", buf, 256);

    // 3. Exhaustive 256-byte charset sweep at first, middle, last, and single-char label positions
    for (int c = 0; c < 256; c++) {
        uint8_t single[3] = {1, (uint8_t)c, 0};
        check("single_char", single, 3);
        uint8_t first[5] = {3, (uint8_t)c, 'b', 'c', 0};
        check("first_char", first, 5);
        uint8_t mid[5] = {3, 'a', (uint8_t)c, 'c', 0};
        check("mid_char", mid, 5);
        uint8_t last[5] = {3, 'a', 'b', (uint8_t)c, 0};
        check("last_char", last, 5);
    }

    // 4. Label length boundaries: 63 (valid), 64 (rejected), 0xc0 (compression pointer rejected)
    buf[0] = 63;
    for (int k = 0; k < 63; k++) buf[1 + k] = (k == 0 || k == 62) ? 'a' : '-';
    buf[64] = 0;
    check("label_63_ok", buf, 65);
    buf[0] = 64;
    for (int k = 0; k < 64; k++) buf[1 + k] = 'a';
    buf[65] = 0;
    check("label_64_bad", buf, 66);
    uint8_t ptr[4] = {3, 'w', 'w', 'w'};
    uint8_t ptr2[6] = {3, 'w', 'w', 'w', 0xc0, 0x0c};
    check("no_root_www", ptr, 4);
    check("compress_ptr_bad", ptr2, 6);

    // 5. Realistic multi-label names + mutations
    static const uint8_t example_com[] = {
        3, 'w', 'w', 'w',
        7, 'e', 'x', 'a', 'm', 'p', 'l', 'e',
        3, 'c', 'o', 'm',
        0
    };
    check("www_example_com", example_com, sizeof(example_com));
    static const uint8_t hyphen_ok[] = {
        7, 'a', '-', '1', '-', 'b', '-', '9',
        4, 'T', 'E', 'S', 'T',
        0
    };
    check("hyphen_mixed_case", hyphen_ok, sizeof(hyphen_ok));
    static const uint8_t lead_hyphen[] = {3, '-', 'a', 'b', 0};
    static const uint8_t trail_hyphen[] = {3, 'a', 'b', '-', 0};
    check("lead_hyphen_bad", lead_hyphen, sizeof(lead_hyphen));
    check("trail_hyphen_bad", trail_hyphen, sizeof(trail_hyphen));

    // 6. 100 randomized valid domain names + single-byte mutations
    static const char alnum[] = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
    for (int t = 0; t < 100; t++) {
        uint64_t n_labs = 1 + (xorshift() % 6);
        uint64_t pos = 0;
        for (uint64_t l = 0; l < n_labs && pos + 20 < 254; l++) {
            uint64_t llen = 1 + (xorshift() % 16);
            if (pos + 1 + llen + 1 > 255) break;
            buf[pos++] = (uint8_t)llen;
            for (uint64_t k = 0; k < llen; k++) {
                if (k > 0 && k + 1 < llen && (xorshift() % 5) == 0) {
                    buf[pos++] = '-';
                } else {
                    buf[pos++] = (uint8_t)alnum[xorshift() % 62];
                }
            }
        }
        buf[pos++] = 0;
        check("rand_valid", buf, pos);
        uint64_t flip = xorshift() % pos;
        uint8_t saved = buf[flip];
        buf[flip] ^= 0x80;
        check("rand_mut_hi", buf, pos);
        buf[flip] = saved;
        check("rand_trunc", buf, pos - 1);
    }

    printf("NATIVE_PASS %d/%d\n", total, total);

#ifdef NATIVE_BENCH
    static const uint8_t bench_name[] = {
        3, 'a', 'p', 'i',
        12, 'm', 'y', '-', 's', 'e', 'r', 'v', 'i', 'c', 'e', '-', '1',
        7, 'e', 'x', 'a', 'm', 'p', 'l', 'e',
        3, 'n', 'e', 't',
        0
    };
    if (g_fn(bench_name, sizeof(bench_name)) != 4) {
        fprintf(stderr, "bench name invalid\n");
        return 1;
    }
    const int ITERS = 2000000;
    volatile uint64_t sink = 0;
    for (int i = 0; i < 50000; i++) sink += g_fn(bench_name, sizeof(bench_name));
    uint64_t best = ~0ULL;
    for (int r = 0; r < 5; r++) {
        uint64_t t0 = now_ns();
        for (int i = 0; i < ITERS; i++) sink += g_fn(bench_name, sizeof(bench_name));
        uint64_t d = now_ns() - t0;
        if (d < best) best = d;
    }
    double ns = (double)best / (double)ITERS;
#if defined(__x86_64__)
    uint64_t best_c = ~0ULL;
    for (int r = 0; r < 5; r++) {
        uint64_t t0 = rdtsc_now();
        for (int i = 0; i < ITERS; i++) sink += g_fn(bench_name, sizeof(bench_name));
        uint64_t d = rdtsc_now() - t0;
        if (d < best_c) best_c = d;
    }
    printf("BENCH_DNS_QNAME ns=%.2f (%.2f ref_cyc) sink=%llu\n",
           ns, (double)best_c / ITERS, (unsigned long long)sink);
#else
    printf("BENCH_DNS_QNAME ns=%.2f sink=%llu\n", ns, (unsigned long long)sink);
#endif
#endif
    return 0;
}
