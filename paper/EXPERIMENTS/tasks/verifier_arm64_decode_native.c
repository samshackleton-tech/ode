/* Real-silicon correctness + optional throughput harness for `verifier_arm64_decode`.
 * Contract ID (identical on x86_64 and arm64):
 *   b4hg3gvremd464singif4wwavi7hdda3r7egai67dbykudaygigq
 *
 * With `--decode IN OUT` after the other arguments it runs no test: it reads blocks of 256 bytes from IN
 * and writes, for each, the 2048 bytes the function wrote and its result (8 bytes, the lowest first) to OUT.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t (*decode_fn)(uint8_t out[2048], const uint8_t text[256], uint64_t n);

#ifdef NATIVE_JIT_BIN
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static decode_fn load_jit(const char *path, size_t entry_off) {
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
    return (decode_fn)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_b4hg3gvremd464singif4wwavi7hdda3r7egai67dbykudaygigq(
    uint8_t out[2048], const uint8_t text[256], uint64_t n);
#define ODE_ENTRY ode_b4hg3gvremd464singif4wwavi7hdda3r7egai67dbykudaygigq
#endif

/* ---- The reference: one word to two records, by the bits of the word. ---- */

#define RET 0xD65F03C0u

static int ref_reg(uint32_t r) {                 /* x0..x3 -> 0..3, x8..x11 -> 4..7, others -> -1 */
    if (r <= 3) return (int)r;
    if (r >= 8 && r <= 11) return (int)r - 4;
    return -1;
}

static int ref_cond(uint32_t c) {                /* lo, hs, ls, hi, eq -> 0..4, others -> -1 */
    switch (c) {
        case 3: return 0;
        case 2: return 1;
        case 9: return 2;
        case 8: return 3;
        case 0: return 4;
        default: return -1;
    }
}

/* Fills rec[0..7] (`op, dst, src, imm` of the first and of the second record); 0 if the word is not taken. */
static int ref_word(uint32_t w, int i, uint32_t rec[8]) {
    int d = ref_reg(w & 31), n = ref_reg((w >> 5) & 31), m = ref_reg((w >> 16) & 31);
    memset(rec, 0, 8 * sizeof(uint32_t));
    rec[0] = 2;
    if (w == RET) { rec[4] = 12; return 1; }
    if ((w & 0xFC000000u) == 0x14000000u) {                         /* b */
        int64_t off = (int64_t)(w & 0x03FFFFFFu);
        if (off >= (1 << 25)) off -= (1 << 26);
        int64_t t = (int64_t)i + off;
        if (t < 0 || t > 63) return 0;
        rec[4] = 11; rec[7] = (uint32_t)(2 * t);
        return 1;
    }
    if ((w & 0xFF000010u) == 0x54000000u) {                         /* b.cond */
        int64_t off = (int64_t)((w >> 5) & 0x7FFFFu);
        if (off >= (1 << 18)) off -= (1 << 19);
        int64_t t = (int64_t)i + off;
        int c = ref_cond(w & 15);
        if (c < 0 || t < 0 || t > 63) return 0;
        rec[4] = 10; rec[5] = (uint32_t)c; rec[7] = (uint32_t)(2 * t);
        return 1;
    }
    if ((w & 0xFFE00000u) == 0xD2800000u) {                         /* movz xd, #imm16 */
        if (d < 0) return 0;
        rec[4] = 1; rec[5] = (uint32_t)d; rec[7] = (w >> 5) & 0xFFFFu;
        return 1;
    }
    if ((w & 0xFFE0FFE0u) == 0xAA0003E0u) {                         /* mov xd, xm */
        if (d < 0 || m < 0) return 0;
        rec[4] = 2; rec[5] = (uint32_t)d; rec[6] = (uint32_t)m;
        return 1;
    }
    if ((w & 0xFFE0FC00u) == 0x8B000000u || (w & 0xFFE0FC00u) == 0xCB000000u) {   /* add / sub xd, xn, xm */
        if (d < 0 || n < 0 || m < 0) return 0;
        if (d == m && d != n) return 0;
        rec[1] = (uint32_t)d; rec[2] = (uint32_t)n;
        rec[4] = (w & 0x40000000u) ? 5 : 3; rec[5] = (uint32_t)d; rec[6] = (uint32_t)m;
        return 1;
    }
    if ((w & 0xFFC00000u) == 0x91000000u || (w & 0xFFC00000u) == 0xD1000000u) {   /* add / sub xd, xn, #imm12 */
        if (d < 0 || n < 0) return 0;
        rec[1] = (uint32_t)d; rec[2] = (uint32_t)n;
        rec[4] = (w & 0x40000000u) ? 6 : 4; rec[5] = (uint32_t)d; rec[7] = (w >> 10) & 0xFFFu;
        return 1;
    }
    if ((w & 0xFFE0FC1Fu) == 0xEB00001Fu) {                         /* cmp xn, xm */
        if (n < 0 || m < 0) return 0;
        rec[4] = 8; rec[5] = (uint32_t)n; rec[6] = (uint32_t)m;
        return 1;
    }
    if ((w & 0xFFC0001Fu) == 0xF100001Fu) {                         /* cmp xn, #imm12 */
        if (n < 0) return 0;
        rec[4] = 9; rec[5] = (uint32_t)n; rec[7] = (w >> 10) & 0xFFFu;
        return 1;
    }
    return 0;
}

static void put32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}

static uint32_t get32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t ref_decode(uint8_t out[2048], const uint8_t text[256]) {
    uint64_t all = 1;
    for (int i = 0; i < 64; i++) {
        uint32_t rec[8];
        if (!ref_word(get32(text + 4 * i), i, rec)) { memset(rec, 0, sizeof rec); all = 0; }
        for (int k = 0; k < 8; k++) put32(out + 32 * i + 4 * k, rec[k]);
    }
    return all;
}

/* ---- Cases ---- */

static int total = 0, failed = 0;

static void run_case(decode_fn fn, const char *label, const uint32_t words[64]) {
    uint8_t text[256], buf[16 + 2048 + 16], exp[2048];
    for (int i = 0; i < 64; i++) put32(text + 4 * i, words[i]);
    memset(buf, 0xA5, sizeof buf);
    uint64_t got_ok = fn(buf + 16, text, 256);
    uint64_t exp_ok = ref_decode(exp, text);
    total++;
    if (got_ok != exp_ok) {
        if (failed < 8) fprintf(stderr, "FAIL %s: result got=%llu exp=%llu\n", label,
                                (unsigned long long)got_ok, (unsigned long long)exp_ok);
        failed++;
        return;
    }
    for (int i = 0; i < 2048; i++) {
        if (buf[16 + i] != exp[i]) {
            if (failed < 8) fprintf(stderr, "FAIL %s: byte %d (instruction %d, word 0x%08x) got=0x%02x exp=0x%02x\n",
                                    label, i, i / 32, (unsigned)words[i / 32], buf[16 + i], exp[i]);
            failed++;
            return;
        }
    }
    for (int i = 0; i < 16; i++) {
        if (buf[i] != 0xA5 || buf[16 + 2048 + i] != 0xA5) {
            if (failed < 8) fprintf(stderr, "FAIL %s: a byte beside the 2048 was written\n", label);
            failed++;
            return;
        }
    }
}

static void fill_ret(uint32_t words[64]) {
    for (int i = 0; i < 64; i++) words[i] = RET;
}

/* One word at every one of the 64 places (a block of `ret` around it). */
static void at_every_place(decode_fn fn, const char *label, uint32_t w) {
    uint32_t words[64];
    for (int base = 0; base < 64; base += 8) {
        fill_ret(words);
        for (int i = base; i < base + 8; i++) words[i] = w;
        run_case(fn, label, words);
    }
}

/* 64 words of one form in one block. */
static uint32_t pending[64];
static int n_pending = 0;
static void push(decode_fn fn, const char *label, uint32_t w) {
    pending[n_pending++] = w;
    if (n_pending == 64) { run_case(fn, label, pending); n_pending = 0; }
}
static void flush(decode_fn fn, const char *label) {
    if (n_pending) {
        while (n_pending < 64) pending[n_pending++] = RET;
        run_case(fn, label, pending);
        n_pending = 0;
    }
}

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint32_t rnd(void) {
    rng_state ^= rng_state >> 12; rng_state ^= rng_state << 25; rng_state ^= rng_state >> 27;
    return (uint32_t)((rng_state * 0x2545F4914F6CDD1DULL) >> 32);
}

/* A word of one of the eleven forms, by its number here (0..10) and its fields. `t` is where a branch
 * at instruction `i` goes. */
static uint32_t mk(int f, uint32_t d, uint32_t n, uint32_t m, uint32_t imm, int i, int t) {
    switch (f) {
        case 0: return 0xD2800000u | ((imm & 0xFFFFu) << 5) | d;                    /* movz xd, #imm16 */
        case 1: return 0xAA0003E0u | (m << 16) | d;                                 /* mov xd, xm */
        case 2: return 0x8B000000u | (m << 16) | (n << 5) | d;                      /* add xd, xn, xm */
        case 3: return 0x91000000u | ((imm & 0xFFFu) << 10) | (n << 5) | d;         /* add xd, xn, #imm12 */
        case 4: return 0xCB000000u | (m << 16) | (n << 5) | d;                      /* sub xd, xn, xm */
        case 5: return 0xD1000000u | ((imm & 0xFFFu) << 10) | (n << 5) | d;         /* sub xd, xn, #imm12 */
        case 6: return 0xEB00001Fu | (m << 16) | (n << 5);                          /* cmp xn, xm */
        case 7: return 0xF100001Fu | ((imm & 0xFFFu) << 10) | (n << 5);             /* cmp xn, #imm12 */
        case 8: return 0x54000000u | (((uint32_t)(t - i) & 0x7FFFFu) << 5) | (imm & 15);   /* b.cond; imm: the condition */
        case 9: return 0x14000000u | ((uint32_t)(t - i) & 0x03FFFFFFu);             /* b */
        default: return RET;
    }
}

/* The code Ode itself writes for four small functions (as the Stage-8 test has them). */
static const uint32_t REAL[4][10] = {
    {0x8B010008u, 0x8B020108u, 0x91001D00u, RET, RET, RET, RET, RET, RET, RET},
    {0xEB01001Fu, 0x54000062u, 0xD2807CE0u, RET, 0xCB010000u, RET, RET, RET, RET, RET},
    {0xEB01001Fu, 0x540000A2u, 0xCB000028u, 0x8B000009u, 0x8B080120u, RET, 0xCB010008u, 0x8B010029u, 0x8B080120u, RET},
    {0xEB01001Fu, 0x54000060u, 0x8B010000u, RET, 0x8B000000u, RET, RET, RET, RET, RET},
};

int main(int argc, char **argv) {
    int arg = 1;
#ifdef NATIVE_JIT_BIN
    if (argc < 3) { fprintf(stderr, "usage: %s text.bin entry_off [--decode IN OUT]\n", argv[0]); return 2; }
    decode_fn fn = load_jit(argv[1], (size_t)strtoull(argv[2], NULL, 0));
    arg = 3;
#else
    decode_fn fn = ODE_ENTRY;
#endif

    if (argc >= arg + 3 && strcmp(argv[arg], "--decode") == 0) {
        FILE *in = fopen(argv[arg + 1], "rb"), *outf = fopen(argv[arg + 2], "wb");
        if (!in || !outf) { perror("fopen"); return 2; }
        uint8_t text[256], buf[16 + 2048 + 16], res[8];
        while (fread(text, 1, 256, in) == 256) {
            memset(buf, 0xA5, sizeof buf);
            uint64_t r = fn(buf + 16, text, 256);
            for (int i = 0; i < 16; i++) if (buf[i] != 0xA5 || buf[16 + 2048 + i] != 0xA5) { fprintf(stderr, "a byte beside the 2048 was written\n"); return 1; }
            for (int i = 0; i < 8; i++) res[i] = (uint8_t)(r >> (8 * i));
            if (fwrite(buf + 16, 1, 2048, outf) != 2048 || fwrite(res, 1, 8, outf) != 8) { perror("fwrite"); return 2; }
        }
        fclose(in);
        if (fclose(outf) != 0) { perror("fclose"); return 2; }
        return 0;
    }

    uint32_t words[64];

    /* 1. Sixty-four `ret`; sixty-four zeros (no form). */
    fill_ret(words);
    run_case(fn, "all-ret", words);
    memset(words, 0, sizeof words);
    run_case(fn, "all-zero", words);

    /* 2. The four real functions, at the start of the block. */
    for (int p = 0; p < 4; p++) {
        fill_ret(words);
        memcpy(words, REAL[p], sizeof REAL[p]);
        run_case(fn, "real", words);
    }

    /* 3. Each register field of each form with each of the 32 registers, the other fields at x1, x2, x9. */
    for (int f = 0; f < 8; f++) {
        for (uint32_t r = 0; r < 32; r++) {
            push(fn, "reg-d", mk(f, r, 2, 9, 5, 0, 0));
            push(fn, "reg-n", mk(f, 1, r, 9, 5, 0, 0));
            push(fn, "reg-m", mk(f, 1, 2, r, 5, 0, 0));
        }
    }
    flush(fn, "reg");

    /* 4. `add`/`sub` of two registers with the three fields over the eight registers and two others:
     *    the destination may be the second source only where it is the first one too. */
    static const uint32_t SOME[10] = {0, 1, 2, 3, 8, 9, 10, 11, 4, 31};
    for (int f = 0; f < 2; f++)
        for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) for (int c = 0; c < 10; c++)
            push(fn, "three-regs", (f ? 0xCB000000u : 0x8B000000u) | (SOME[c] << 16) | (SOME[b] << 5) | SOME[a]);
    flush(fn, "three-regs");

    /* 5. Numbers: the ends and some between. */
    static const uint32_t IMM16[8] = {0, 1, 255, 256, 999, 4095, 32768, 65535};
    static const uint32_t IMM12[8] = {0, 1, 7, 255, 256, 2047, 2048, 4095};
    for (int k = 0; k < 8; k++) {
        push(fn, "imm", 0xD2800000u | (IMM16[k] << 5) | 3);
        push(fn, "imm", 0x91000000u | (IMM12[k] << 10) | (1u << 5) | 8);
        push(fn, "imm", 0xD1000000u | (IMM12[k] << 10) | (9u << 5) | 9);
        push(fn, "imm", 0xF100001Fu | (IMM12[k] << 10) | (11u << 5));
    }
    flush(fn, "imm");

    /* 6. Branches: from every place to the first and the last instruction, to itself, and one step
     *    outside at each end; and the largest fields. */
    for (int form = 0; form < 2; form++) {
        uint32_t mask = form ? 0x03FFFFFFu : 0x7FFFFu;
        for (int i = 0; i < 64; i++) {
            static const int TO[5] = {0, 63, -1, 64, 1000};
            for (int k = 0; k < 6; k++) {
                int t = (k == 5) ? i : TO[k];
                uint32_t off = (uint32_t)(t - i) & mask;
                fill_ret(words);
                words[i] = form ? (0x14000000u | off) : (0x54000000u | (off << 5) | 3);
                if (t >= 0 && t <= 63 && words[i] != mk(form ? 9 : 8, 0, 0, 0, 3, i, t)) { fprintf(stderr, "internal: branch word\n"); return 2; }
                run_case(fn, "branch", words);
            }
            fill_ret(words);
            words[i] = form ? (0x14000000u | (mask >> 1)) : (0x54000000u | ((mask >> 1) << 5));          /* farthest forward */
            run_case(fn, "branch-far", words);
            words[i] = form ? (0x14000000u | ((mask >> 1) + 1)) : (0x54000000u | (((mask >> 1) + 1) << 5));  /* farthest back */
            run_case(fn, "branch-far", words);
        }
    }

    /* 7. The sixteen conditions, and the bit of `b.cond` that must be 0. */
    for (uint32_t c = 0; c < 16; c++) {
        push(fn, "cond", 0x54000020u | c);
        push(fn, "cond", 0x54000030u | c);
    }
    flush(fn, "cond");

    /* 8. Each form with each one of its 32 bits turned over (fields at x1, x2, x9, 5; a branch of +1). */
    for (int f = 0; f < 11; f++) {
        uint32_t w = mk(f, 1, 2, 9, f == 8 ? 3 : 5, 0, 1);
        push(fn, "form", w);
        for (int bit = 0; bit < 32; bit++) push(fn, "bit", w ^ (1u << bit));
    }
    flush(fn, "bit");
    for (int f = 0; f < 11; f++) at_every_place(fn, "place", mk(f, 1, 2, 9, f == 8 ? 3 : 5, 0, 1));

    /* 9. 256 blocks of words made at random: any word; a form with its low 21 bits at random; a form
     *    with registers among the eight, numbers at random and branches into the block. */
    for (int t = 0; t < 256; t++) {
        for (int i = 0; i < 64; i++) {
            uint32_t r = rnd(), kind = rnd() % 4;
            int f = (int)(rnd() % 11);
            if (kind == 0) words[i] = r;
            else if (kind == 1) words[i] = mk(f, 0, 0, 0, 0, 0, 0) ^ (r & 0x001FFFFFu);
            else {
                static const uint32_t CONDS[4] = {0, 3, 8, 11};
                words[i] = mk(f, SOME[rnd() % 8], SOME[rnd() % 8], SOME[rnd() % 8], f == 8 ? CONDS[r >> 30] : r, i, (int)(r % 64));
            }
        }
        run_case(fn, "random", words);
    }

    if (failed != 0) {
        fprintf(stderr, "NATIVE_FAIL %d/%d\n", failed, total);
        return 1;
    }

#ifdef NATIVE_BENCH
    uint8_t text[256], out[2048];
    for (int i = 0; i < 64; i++) put32(text + 4 * i, mk(i % 11, 1, 2, 9, 5, i, i));
    volatile uint64_t sink = 0;
    for (int w = 0; w < 20000; w++) sink ^= fn(out, text, 256);
    double best_ns = 1e18;
    const int ITERS = 200000;
    for (int trial = 0; trial < 9; trial++) {
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        uint64_t acc = 0;
        for (int it = 0; it < ITERS; it++) {
            acc ^= fn(out, text, 256);
            text[5] = (uint8_t)(it + (int)acc);
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        sink ^= acc ^ out[16];
        double ns = ((double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec)) / (double)ITERS;
        if (ns < best_ns) best_ns = ns;
    }
    double gib_s = (256.0 / best_ns) * 1e9 / (1024.0 * 1024.0 * 1024.0);
    printf("NATIVE_BENCH %.2f ns/256B (%.3f GiB/s) sink=%llu\n",
           best_ns, gib_s, (unsigned long long)sink);
#endif
    printf("NATIVE_PASS %d/%d\n", total, total);
    return 0;
}
