#define NATIVE_SYM ode_ssocq3lb57zu6oypfndf45xqyqke3e5fffkpe4cmjik4p6cwurda
#define RECORD_READER
#include "codec_test.h"

static uint64_t reference(const uint8_t *src, size_t n) {
    const uint64_t invalid = UINT64_C(1) << 32;
    if (!n || n > 8 || n % 2) return invalid;
    uint32_t word = 0;
    for (size_t i = 0; i < n; ++i) {
        unsigned c = src[i];
        if (c >= '0' && c <= '9') word = 16 * word + c - '0';
        else if ((c | 32) >= 'a' && (c | 32) <= 'f') word = 16 * word + (c | 32) - 'a' + 10;
        else return invalid;
    }
    return word;
}

static void examples(void) {
    uint8_t field[] = "Fe02bC8d90";
    for (size_t n = 0; n <= 10; ++n) sweep(field, n);
    for (unsigned pair = 0; pair <= 65535; ++pair) {
        field[0] = pair >> 8;
        field[1] = (uint8_t)pair;
        check(field, 2);
    }
    check((const uint8_t *)"FFFFFFFF", 8);
    check((const uint8_t *)"00+A", 4);
    check((const uint8_t *)"+1", 2);
}
