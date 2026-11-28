/* Native hardware test harness for verified `verifier_farkas_arena` bundles.
 *
 * Mode 1 (ELF64 x86-64 Linux, link directly against candidate .o):
 *   cc -O2 verifier_farkas_arena_native.c candidate.o -o run_test && ./run_test
 *
 * Mode 2 (Apple Silicon macOS AArch64, raw .text bytes + entry offset):
 *   cc -O2 -DNATIVE_JIT_BIN verifier_farkas_arena_native.c -o run_test && ./run_test text.bin ENTRY_OFF
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*vfa_fn_t)(
    const uint8_t *rows, uint64_t n,
    const uint8_t *steps, uint64_t m,
    uint64_t split_b);

#ifdef NATIVE_JIT_BIN
#include <pthread.h>
#include <sys/mman.h>
#include <unistd.h>
#include <libkern/OSCacheControl.h>

static vfa_fn_t load_jit_fn(const char *path, size_t entry_off, void **out_buf, size_t *out_sz) {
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
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, (size_t)sz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, (size_t)sz);
    free(tmp);
    *out_buf = mem;
    *out_sz = map_sz;
    return (vfa_fn_t)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_uc5n73ihlnf5sn3rerxvhxdpnt5jvmk36mb25rfhalyohgu64leq(
    const uint8_t *rows, uint64_t n,
    const uint8_t *steps, uint64_t m,
    uint64_t split_b);
#endif

static const uint32_t MAGIC_ODEQ = 0x4F444551u; /* 1329874257 */

static void put_u32(uint8_t *p, size_t off, uint32_t v) {
    p[off + 0] = (uint8_t)(v & 0xffu);
    p[off + 1] = (uint8_t)((v >> 8) & 0xffu);
    p[off + 2] = (uint8_t)((v >> 16) & 0xffu);
    p[off + 3] = (uint8_t)((v >> 24) & 0xffu);
}

static uint32_t get_u32(const uint8_t *p, size_t off) {
    return (uint32_t)p[off + 0]
        | ((uint32_t)p[off + 1] << 8)
        | ((uint32_t)p[off + 2] << 16)
        | ((uint32_t)p[off + 3] << 24);
}

static void put_row(uint8_t *rows, size_t row_idx, const uint32_t vals[16]) {
    for (size_t k = 0; k < 16; k++) {
        put_u32(rows, row_idx * 64 + k * 4, vals[k]);
    }
}

static void derive_row(uint8_t *rows, size_t dst, size_t a, uint32_t wa, size_t b, uint32_t wb) {
    for (size_t k = 0; k < 16; k++) {
        uint32_t av = get_u32(rows, a * 64 + k * 4);
        uint32_t bv = get_u32(rows, b * 64 + k * 4);
        uint32_t dv = (uint32_t)(wa * av + wb * bv);
        put_u32(rows, dst * 64 + k * 4, dv);
    }
}

static void put_step(uint8_t *steps, size_t off, uint32_t a, uint32_t wa, uint32_t b, uint32_t wb) {
    put_u32(steps, off + 0, a);
    put_u32(steps, off + 4, wa);
    put_u32(steps, off + 8, b);
    put_u32(steps, off + 12, wb);
}

static void put_hdr(uint8_t *steps, uint32_t magic, uint32_t flags,
                    uint32_t n1, uint32_t s1, uint32_t o1,
                    uint32_t n2, uint32_t s2, uint32_t o2) {
    put_u32(steps, 0, magic);
    put_u32(steps, 4, flags);
    put_u32(steps, 8, n1);
    put_u32(steps, 12, s1);
    put_u32(steps, 16, o1);
    put_u32(steps, 20, n2);
    put_u32(steps, 24, s2);
    put_u32(steps, 28, o2);
}

/* Build a valid 2-block certificate into `rows[0..n)` split at `split_b` and `steps[0..m)`.
 * Block 1 uses weights (wa, wb) to cancel +x and -x -> -1 (0xFFFFFFFF) with all vars 0.
 * Block 2 uses a 4-step DAG exercising all weights 1..8 and mod-2^32 wraparound -> 0x80000000. */
static void build_valid_pair(uint8_t *rows, size_t split_b, uint8_t *steps,
                             uint32_t wa1, uint32_t wb1) {
    memset(rows, 0, 4096);
    memset(steps, 0, 1024);

    /* Block 1 at rows[0 .. split_b): 2 initial rows, 1 step.
     * Row 0: c0 = 0xFFFFFFFF (-1), c1 = +wb1, c15 = -wb1
     * Row 1: c0 = 0,               c1 = -wa1, c15 = +wa1
     * Step 0: wa1 * row0 + wb1 * row1 => c0 = -wa1 (negative for wa1 in 1..8!), c1 = 0, c15 = 0. */
    uint32_t r0[16] = {0};
    uint32_t r1[16] = {0};
    r0[0] = 0xFFFFFFFFu;
    r0[1] = wb1;
    r0[15] = (uint32_t)(0u - wb1);
    r1[0] = 0u;
    r1[1] = (uint32_t)(0u - wa1);
    r1[15] = wa1;
    put_row(rows, 0, r0);
    put_row(rows, 1, r1);
    derive_row(rows, 2, 0, wa1, 1, wb1);
    put_step(steps, 32, 0, wa1, 1, wb1);

    /* Block 2 at rows[split_b .. n): 2 initial rows, 4 steps exercising weights 3, 5, 6, 7, 8, 2, 1, 4.
     * Initial rows:
     *   row 0: c0 = 0x10000000, c2 = 1, c7 = 0xFFFFFFFE (-2), c14 = 5
     *   row 1: c0 = 0x20000000, c2 = 3, c7 = 1,               c14 = 0xFFFFFFFB (-5)
     * Step 0 (row 2 = 3*row0 + 1*row1)
     * Step 1 (row 3 = 2*row2 + 4*row0)
     * Step 2 (row 4 = 5*row3 + 6*row1)
     * Step 3 (row 5 = 7*row4 + 8*row2) -- then pick a clean cancelling row 6 -> 0x80000000!
     * Actually let's set row 2 as initial cancelling complement for row 5 so step 4 yields exact 0x80000000! */
    uint8_t *b2 = rows + split_b;
    uint32_t b2_0[16] = {0};
    uint32_t b2_1[16] = {0};
    uint32_t b2_2[16] = {0};
    b2_0[0] = 0x11111111u; b2_0[3] = 7u; b2_0[9] = 0x80000003u; b2_0[15] = 0x12345678u;
    b2_1[0] = 0x22222222u; b2_1[3] = 0xFFFFFFFDu; b2_1[9] = 19u; b2_1[15] = 0xFEDCBA98u;
    put_row(b2, 0, b2_0);
    put_row(b2, 1, b2_1);
    /* Temporarily place steps 0..3 at rows 3..6 (with row 2 reserved as cancelling init row): */
    derive_row(b2, 3, 0, 3, 1, 2);
    derive_row(b2, 4, 3, 4, 0, 5);
    derive_row(b2, 5, 4, 6, 1, 7);
    /* Set row 2 so that 1 * row5 + 8 * row2 => c0 = 0x80000000, c1..c15 = 0:
     * Pick even/8-divisible complements? Simpler: step 3 uses wb=1 so row2 = target - 8*row5! */
    derive_row(b2, 6, 5, 8, 2, 1); /* dummy first; compute exact row2 below */
    b2_2[0] = (uint32_t)(0x80000000u - 8u * get_u32(b2, 5 * 64 + 0));
    for (size_t k = 1; k < 16; k++) {
        b2_2[k] = (uint32_t)(0u - 8u * get_u32(b2, 5 * 64 + k * 4));
    }
    put_row(b2, 2, b2_2);
    derive_row(b2, 6, 5, 8, 2, 1);

    /* Put Block 2's 4 steps at byte offset 64: */
    put_step(steps, 64 + 0,  0, 3, 1, 2);
    put_step(steps, 64 + 16, 3, 4, 0, 5);
    put_step(steps, 64 + 32, 4, 6, 1, 7);
    put_step(steps, 64 + 48, 5, 8, 2, 1);

    put_hdr(steps, MAGIC_ODEQ, 0,
            2, 1, 32,
            3, 4, 64);
}

static int g_tests = 0;
static int g_fails = 0;

static void check(const char *name, uint64_t got, uint64_t want) {
    g_tests++;
    if (got != want) {
        fprintf(stderr, "FAIL [%s]: got=%llu want=%llu\n",
                name, (unsigned long long)got, (unsigned long long)want);
        g_fails++;
    }
}

int main(int argc, char **argv) {
    vfa_fn_t fn = NULL;
#ifdef NATIVE_JIT_BIN
    void *jbuf = NULL;
    size_t jsz = 0;
    if (argc != 3) { fprintf(stderr, "usage: %s text.bin entry_off\n", argv[0]); return 2; }
    fn = load_jit_fn(argv[1], (size_t)strtoull(argv[2], NULL, 0), &jbuf, &jsz);
#else
    (void)argc; (void)argv;
    fn = ode_uc5n73ihlnf5sn3rerxvhxdpnt5jvmk36mb25rfhalyohgu64leq;
#endif

    /* Allocate 128-byte-aligned disjoint arenas (valid for both 64B x86-64 and 128B Apple Silicon). */
    uint8_t *rows = NULL;
    uint8_t *steps = NULL;
    if (posix_memalign((void **)&rows, 128, 4096) != 0) return 2;
    if (posix_memalign((void **)&steps, 128, 1024) != 0) return 2;

    /* 1. Positive tests across all (wa1, wb1) in 1..8 and multiple 128B-aligned split points */
    const uint64_t splits[] = {256, 384, 512, 1024};
    for (size_t si = 0; si < 4; si++) {
        uint64_t sp = splits[si];
        for (uint32_t w = 1; w <= 8; w++) {
            build_valid_pair(rows, (size_t)sp, steps, w, 9u - w);
            check("valid_all_weights", fn(rows, 4096, steps, 1024, sp), 1);
        }
    }

#ifndef NATIVE_JIT_BIN
    /* 2. x86-64-only 64-byte split (192 is a multiple of 64, NOT 128) */
    build_valid_pair(rows, 192, steps, 5, 7);
    check("valid_x86_64B_split_192", fn(rows, 4096, steps, 1024, 192), 1);
#endif

    /* 3. Non-increasing step offsets (o2 < o1) and tight exact buffer bounds */
    build_valid_pair(rows, 256, steps, 3, 6);
    {
        uint8_t tmp[64];
        memcpy(tmp, steps + 64, 64);
        memcpy(steps + 96, steps + 32, 16);
        memcpy(steps + 32, tmp, 64);
        put_hdr(steps, MAGIC_ODEQ, 0, 2, 1, 96, 3, 4, 32);
        check("valid_o2_lt_o1_exact_m", fn(rows, 256 + 7 * 64, steps, 112, 256), 1);
    }

    /* 4. Header rejection tests */
    build_valid_pair(rows, 256, steps, 2, 3);
    check("bad_m_short_31", fn(rows, 4096, steps, 31, 256), 0);
    check("bad_m_zero",     fn(rows, 4096, steps, 0,  256), 0);

    put_u32(steps, 0, MAGIC_ODEQ ^ 1u);
    check("bad_magic", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 4, 1u);
    check("bad_flags", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 8, 0u);
    check("bad_n1_zero", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 12, 0u);
    check("bad_s1_zero", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 12, 257u);
    check("bad_s1_257", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 8, 4u); /* (4 + 1) * 64 = 320 > 256 */
    check("bad_b1_row_oob", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 16, 31u);
    check("bad_o1_lt_32", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 16, 1012u); /* 1012 + 16 > 1024 */
    check("bad_o1_oob", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 20, 0u);
    check("bad_n2_zero", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 24, 0u);
    check("bad_s2_zero", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 24, 257u);
    check("bad_s2_257", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    check("bad_b2_row_oob", fn(rows, 256 + 6 * 64, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 28, 28u);
    check("bad_o2_lt_32", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 28, 976u); /* 976 + 64 > 1024 */
    check("bad_o2_oob", fn(rows, 4096, steps, 1024, 256), 0);

    /* 5. Step DAG acyclicity & weight range forgeries */
    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 32 + 0, 2u); /* a_idx == cur (self-reference!) */
    check("bad_dag_a_eq_cur", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 32 + 8, 3u); /* b_idx > cur */
    check("bad_dag_b_gt_cur", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 32 + 4, 0u); /* wa == 0 */
    check("bad_wa_0", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 32 + 4, 9u); /* wa == 9 */
    check("bad_wa_9", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 64 + 48 + 12, 0u); /* wb == 0 in Block 2 step 3 */
    check("bad_wb_0_b2", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 2, 3);
    put_u32(steps, 64 + 48 + 12, 9u); /* wb == 9 in Block 2 step 3 */
    check("bad_wb_9_b2", fn(rows, 4096, steps, 1024, 256), 0);

    /* 6. Single-bit lane forgeries across all 16 lanes in Block 1 and Block 2 */
    for (size_t k = 0; k < 16; k++) {
        build_valid_pair(rows, 256, steps, 7, 5);
        rows[2 * 64 + k * 4] ^= 1u;
        check("bad_lane_flip_b1", fn(rows, 4096, steps, 1024, 256), 0);

        build_valid_pair(rows, 256, steps, 7, 5);
        rows[256 + 5 * 64 + k * 4] ^= 1u;
        check("bad_lane_flip_b2_mid", fn(rows, 4096, steps, 1024, 256), 0);
    }

    /* 7. Contradiction (`q`) forgeries: c0 = 0x7FFFFFFF (just below SIGN32!), c0 = 0, nonzero vars */
    build_valid_pair(rows, 256, steps, 1, 1);
    /* Make Block 2's final row have c0 = 0x7FFFFFFF instead of 0x80000000 (consistent with step 3!) */
    put_u32(rows + 256, 2 * 64 + 0, get_u32(rows + 256, 2 * 64 + 0) - 1u);
    derive_row(rows + 256, 6, 5, 8, 2, 1);
    check("bad_q_c0_7fffffff", fn(rows, 4096, steps, 1024, 256), 0);

    build_valid_pair(rows, 256, steps, 1, 1);
    put_u32(rows + 256, 2 * 64 + 0, (uint32_t)(0u - 8u * get_u32(rows + 256, 5 * 64 + 0)));
    derive_row(rows + 256, 6, 5, 8, 2, 1);
    check("bad_q_c0_zero", fn(rows, 4096, steps, 1024, 256), 0);

    for (size_t k = 1; k < 16; k++) {
        build_valid_pair(rows, 256, steps, 1, 1);
        put_u32(rows + 256, 2 * 64 + k * 4, get_u32(rows + 256, 2 * 64 + k * 4) + 1u);
        derive_row(rows + 256, 6, 5, 8, 2, 1);
        check("bad_q_nonzero_var", fn(rows, 4096, steps, 1024, 256), 0);
    }

    free(rows);
    free(steps);
#ifdef NATIVE_JIT_BIN
    munmap(jbuf, jsz);
#endif
    if (g_fails != 0) {
        fprintf(stderr, "NATIVE_FAIL (%d/%d failed)\n", g_fails, g_tests);
        return 1;
    }
    printf("NATIVE_PASS (%d tests)\n", g_tests);
    return 0;
}
