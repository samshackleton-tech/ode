#define NATIVE_SYM ode_s3xeqviywdeppqmcbbjlmuj3wqlmtwficwxndxhkkyroagouub3q
#define RECORD_READER
#include "codec_test.h"

static uint64_t reference(const uint8_t *src, size_t n) {
    if (n < 2 || n % 2) return 0;
    for (size_t i = 0; i < n; i += 2) {
        int a = (int)src[i] - 128, b = (int)src[i + 1] - 128;
        if (i ? a + b != 0 : a + b >= 0) return 0;
    }
    return 1;
}

static void examples(void) {
    uint8_t rows[65535];
    memset(rows, 128, sizeof rows);
    rows[0] = 127;
    sweep(rows, 64);
    for (size_t n = 0; n < 100; ++n) check(rows, n);
    check(rows, sizeof rows);
    check(rows, sizeof rows - 1);
    for (unsigned pair = 0; pair <= 65535; ++pair) {
        rows[2] = pair >> 8;
        rows[3] = (uint8_t)pair;
        check(rows + 2, 2);  /* Every pair as constants. */
        check(rows, 4);      /* And as coefficients. */
    }
}
