/* Real-silicon correctness + optional throughput harness for `ct_base32_decode`.
 * Contract ID (identical on x86_64 and arm64):
 *   isqibtoqwc52rjd2ds7iezgfqxnmicod24i7qrg4pv4krdht3j6a
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t (*u16_fn)(const uint8_t inp[60], uint64_t n);

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static u16_fn load_jit(const char *path, size_t entry_off) {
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
    return (u16_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_isqibtoqwc52rjd2ds7iezgfqxnmicod24i7qrg4pv4krdht3j6a(
    const uint8_t inp[60], uint64_t n);
#endif



static uint64_t ref_len(const uint8_t *inp, uint64_t n) {
    uint64_t i = 0, acc = 0;
    while (i < n) {
        if (i + 1 >= n) return 0;
        uint32_t w = inp[i] + 256U * inp[i + 1];
        if (w < 0xD800) { acc += (w < 0x80) ? 1 : (w < 0x800) ? 2 : 3; i += 2; }
        else if (w <= 0xDBFF) {
            if (i + 3 >= n) return 0;
            uint32_t w2 = inp[i + 2] + 256U * inp[i + 3];
            if (w2 < 0xDC00 || w2 > 0xDFFF) return 0;
            acc += 4; i += 4;
        }
        else if (w <= 0xDFFF) return 0;
        else { acc += 3; i += 2; }
    }
    return acc + 1;
}
static int run_case(u16_fn fn, const char *label, const uint8_t *inp, uint64_t n) {
    uint64_t got = fn(inp, n), want = ref_len(inp, n);
    if (got != want) {
        fprintf(stderr, "FAIL %s: got=%llu want=%llu (n=%llu)\n", label,
                (unsigned long long)got, (unsigned long long)want, (unsigned long long)n);
        return 1;
    }
    return 0;
}
static void put16(uint8_t *b, int idx, uint32_t w) { b[idx] = (uint8_t)w; b[idx + 1] = (uint8_t)(w >> 8); }
int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    size_t entry_off = (argc >= 3) ? (size_t)strtoull(argv[2], NULL, 0) : 0;
    u16_fn fn = load_jit(argv[1], entry_off);
#else
    (void)argc; (void)argv;
    u16_fn fn = ode_isqibtoqwc52rjd2ds7iezgfqxnmicod24i7qrg4pv4krdht3j6a;
#endif
    int total = 0, failed = 0;
    uint8_t inp[60];
    memset(inp, 0, sizeof(inp));
    failed += run_case(fn, "empty", inp, 0); total++;
    const uint32_t units[] = {0x41, 0xE9, 0x20AC, 0xD7FF, 0xE000, 0xFFFF, 0x80, 0x7FF, 0x800};
    for (unsigned u = 0; u < sizeof(units) / sizeof(units[0]); u++) {
        put16(inp, 0, units[u]);
        failed += run_case(fn, "single-unit", inp, 2); total++;
    }
    put16(inp, 0, 0xD83D); put16(inp, 2, 0xDE00);
    failed += run_case(fn, "surrogate-pair", inp, 4); total++;
    put16(inp, 0, 0xD83D);
    failed += run_case(fn, "lone-high", inp, 2); total++;
    put16(inp, 0, 0xDE00);
    failed += run_case(fn, "lone-low", inp, 2); total++;
    failed += run_case(fn, "odd", inp, 1); total++;
    failed += run_case(fn, "truncated-pair", inp, 3); total++;
    uint64_t rng = 0x517cc1b727220a95ULL;
    for (int t = 0; t < 64; t++) {
        for (int i = 0; i < 60; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            inp[i] = (uint8_t)(rng >> 32);
        }
        failed += run_case(fn, "random", inp, (uint64_t)(t % 31) * 2); total++;
    }
    printf("NATIVE_%s %d/%d\n", failed ? "FAIL" : "PASS", total - failed, total);
    return failed ? 1 : 0;
}
