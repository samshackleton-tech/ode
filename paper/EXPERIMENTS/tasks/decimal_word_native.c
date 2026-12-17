#define NATIVE_SYM ode_e77dynin5slf5gx3aiikcd263i223qij2mvpvw4xreeq4fb3fy6q
#define RECORD_READER
#include "codec_test.h"

static uint64_t reference(const uint8_t *src, size_t n) {
    const uint64_t invalid = UINT64_C(1) << 32;
    uint64_t a = 0;
    for (size_t i = 0; i < n; ++i) {
        if (src[i] < '0' || src[i] > '9') return invalid;
        a = 10 * a + (src[i] - '0');
        if (a > UINT32_MAX) return invalid;
    }
    return n ? a : invalid;
}

static void examples(void) {
    uint8_t digits[] = "4294967295";
    sweep(digits, 10);
    uint8_t text[65535];
    memset(text, '0', sizeof text);
    for (size_t n = 0; n <= 64; ++n) check(text, n);
    for (unsigned long long i = 4294967000ULL; i < 4294967600ULL; ++i) {
        int n = snprintf((char *)text, 32, "%llu", i);
        check(text, (size_t)n);
    }
    memset(text, '0', sizeof text);
    memcpy(text + sizeof text - 10, digits, 10);
    check(text, sizeof text);
    text[sizeof text - 1]++;
    check(text, sizeof text);
}
