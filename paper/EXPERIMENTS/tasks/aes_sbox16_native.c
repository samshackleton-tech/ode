/* Real-silicon correctness + optional throughput harness for `ct_base32_decode`.
 * Contract ID (identical on x86_64 and arm64):
 *   mjtozeu66q4h5ailsb5x6gmhy4ysufjd5cnwuzugtgt44yxihwua
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t (*aes_fn)(uint8_t out[16], const uint8_t inp[16], uint64_t n);

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static aes_fn load_jit(const char *path, size_t entry_off) {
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
    return (aes_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_mjtozeu66q4h5ailsb5x6gmhy4ysufjd5cnwuzugtgt44yxihwua(
    uint8_t out[16], const uint8_t inp[16], uint64_t n);
#endif


static uint8_t ref_xtime(uint8_t a) {
    return (uint8_t)((a << 1) ^ ((a & 0x80) ? 0x1b : 0x00));
}
static uint8_t ref_gf_mul(uint8_t a, uint8_t b) {
    uint8_t acc = 0;
    for (int k = 0; k < 8; k++) {
        if (b & 1) acc ^= a;
        a = ref_xtime(a);
        b >>= 1;
    }
    return acc;
}
static uint8_t ref_sbox(uint8_t x) {
    uint8_t inv = 0;
    if (x != 0) {
        uint8_t r = 1, base = x;
        unsigned e = 254;
        while (e) { if (e & 1) r = ref_gf_mul(r, base); base = ref_gf_mul(base, base); e >>= 1; }
        inv = r;
    }
    uint8_t y = inv;
    uint8_t s = (uint8_t)(y ^ ((y << 1) | (y >> 7)) ^ ((y << 2) | (y >> 6)) ^ ((y << 3) | (y >> 5)) ^ ((y << 4) | (y >> 4)) ^ 0x63);
    return s;
}
static int run_case(aes_fn fn, const char *label, const uint8_t inp[16]) {
    uint8_t got[16], want[16];
    memset(got, 0xCC, sizeof(got));
    for (int i = 0; i < 16; i++) want[i] = ref_sbox(inp[i]);
    uint64_t r_got = fn(got, inp, 16);
    uint64_t r_want = ref_sbox(inp[0]);
    if (r_got != r_want || memcmp(got, want, 16) != 0) {
        fprintf(stderr, "FAIL %s: ret got=%llu want=%llu\n", label, (unsigned long long)r_got, (unsigned long long)r_want);
        return 1;
    }
    return 0;
}
int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    size_t entry_off = (argc >= 3) ? (size_t)strtoull(argv[2], NULL, 0) : 0;
    aes_fn fn = load_jit(argv[1], entry_off);
#else
    (void)argc; (void)argv;
    aes_fn fn = ode_mjtozeu66q4h5ailsb5x6gmhy4ysufjd5cnwuzugtgt44yxihwua;
#endif
    int total = 0, failed = 0;
    uint8_t inp[16];
    if (ref_sbox(0x00) != 0x63 || ref_sbox(0x01) != 0x7c || ref_sbox(0x53) != 0xed || ref_sbox(0xff) != 0x16) {
        fprintf(stderr, "FAIL C reference sbox self-check\n");
        return 1;
    }
    for (int b = 0; b < 256; b++) {
        for (int i = 0; i < 16; i++) inp[i] = (uint8_t)(b + i * 37);
        inp[0] = (uint8_t)b;
        failed += run_case(fn, "byte-sweep", inp); total++;
    }
    uint64_t rng = 0x517cc1b727220a95ULL;
    for (int t = 0; t < 64; t++) {
        for (int i = 0; i < 16; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            inp[i] = (uint8_t)(rng >> 32);
        }
        failed += run_case(fn, "random", inp); total++;
    }
    printf("NATIVE_%s %d/%d\n", failed ? "FAIL" : "PASS", total - failed, total);
    return failed ? 1 : 0;
}
