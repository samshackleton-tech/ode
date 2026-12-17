#define NATIVE_SYM ode_wghfepzfq4gjz6bger4imh4apagz3ud35cso53nrz6azrd3ahchq
#define RECORD_READER
#include "codec_test.h"

static uint64_t reference(const uint8_t *src, size_t n) {
    static const char alphabet[] = "abcdefghijklmnopqrstuvwxyz234567";
    if (n != 52 || (src[51] != 'a' && src[51] != 'q')) return 0;
    for (size_t i = 0; i < 51; ++i)
        if (!memchr(alphabet, src[i], 32)) return 0;
    return 1;
}

static void examples(void) {
    uint8_t name[] = "wghfepzfq4gjz6bger4imh4apagz3ud35cso53nrz6azrd3ahchq";
    for (size_t n = 0; n <= sizeof name; ++n) check(name, n);
    sweep(name, 52);
    memset(name, '7', 51);
    name[51] = 'a';
    sweep(name, 52);
}
