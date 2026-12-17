/* Run one selected entry. The same typed call tests an ELF export and
   the instructions placed by the AArch64 native runner. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(RECORD_READER)
typedef uint64_t entry_fn(const uint8_t *, uint64_t);
#elif defined(BLOCK_COMPRESSION)
typedef void entry_fn(uint8_t *, const uint8_t *, const uint8_t *, uint64_t, uint64_t);
#else
typedef uint64_t entry_fn(uint8_t *, const uint8_t *, uint64_t);
#endif
typedef entry_fn *codec_fn;
static codec_fn g_fn = NULL;

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static codec_fn load_jit(const char *path, size_t entry_off) {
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
    return (codec_fn)((uint8_t *)mem + entry_off);
}
#else
extern entry_fn NATIVE_SYM;
#endif

static unsigned cases;
#ifdef RECORD_READER
static uint64_t reference(const uint8_t *src, size_t n);
static void check(const uint8_t *src, size_t n) {
    uint8_t copy[65535 + 64];
    if (n > 65535) abort();
    uint64_t expected = reference(src, n);
    uint8_t *input = copy + (cases % 64);
    memcpy(input, src, n);
    uint64_t actual = g_fn(input, n);
    ++cases;
    if (actual != expected || memcmp(input, src, n)) {
        fprintf(stderr, "case %u, length %zu: got %llu, expected %llu\n",
                cases, n, (unsigned long long)actual, (unsigned long long)expected);
        exit(1);
    }
}

/* Include every one-byte change to a valid field. Restore the original. */
static void sweep(uint8_t *src, size_t n) {
    check(src, n);
    for (size_t i = 0; i < n; ++i) {
        uint8_t byte = src[i];
        for (unsigned v = 0; v < 256; ++v) {
            src[i] = (uint8_t)v;
            check(src, n);
        }
        src[i] = byte;
    }
}
#elif !defined(BLOCK_COMPRESSION)
static void check(const uint8_t *src, size_t n, uint64_t result,
                  const uint8_t *data, size_t used) {
    uint8_t in[MAX_SRC + 16], out[OUT_BYTES + 16], expected[OUT_BYTES + 16];
    if (n > MAX_SRC || used > OUT_BYTES) abort();
    memset(in, 0x59, sizeof in);
    if (n) memcpy(in + 7, src, n);
    memset(out, 0xa5, sizeof out);
    memset(expected, 0xa5, sizeof expected);
    memset(expected + 5, 0, OUT_BYTES);
    if (used) memcpy(expected + 5, data, used);
    uint64_t value = g_fn(out + 5, in + 7, n);
    ++cases;
    if (value != result || memcmp(out, expected, sizeof out) || (n && memcmp(in + 7, src, n))) {
        fprintf(stderr, "case %u, input %zu: got %llu, expected %llu; check output and padding\n",
                cases, n, (unsigned long long)value, (unsigned long long)result);
        exit(1);
    }
}
#endif

static void examples(void);
int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc != 3) return 2;
    g_fn = load_jit(argv[1], (size_t)strtoull(argv[2], NULL, 0));
#else
    (void)argc; (void)argv;
    g_fn = NATIVE_SYM;
#endif
    examples();
    if (!cases) return 2;
    printf("NATIVE_PASS %u/%u\n", cases, cases);
    return 0;
}
