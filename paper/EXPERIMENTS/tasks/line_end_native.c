#define NATIVE_SYM ode_2b2tr2v72a6cmzr3nrpecy2zu5dhp3ahbjirgybyvyxaqst6gn3q
#define RECORD_READER
#include "codec_test.h"

static uint64_t reference(const uint8_t *src, size_t n) {
    const uint8_t *p = memchr(src, '\n', n);
    return p ? (size_t)(p - src) : n;
}

static void examples(void) {
    uint8_t name[] = "for ode_2b2tr2v72a6cmzr3nrpecy2zu5dhp3ahbjirgybyvyxaqst6gn3q";
    sweep(name, sizeof name - 1);
    uint8_t buf[65535];
    memset(buf, ' ', sizeof buf);
    for (size_t n = 0; n <= 256; ++n) {
        check(buf, n);
        for (size_t i = 0; i < n; ++i) {
            buf[i] = '\n';
            check(buf, n);
            buf[i] = ' ';
        }
    }
    check(buf, sizeof buf);
    buf[65533] = '\r'; buf[65534] = '\n';
    check(buf, sizeof buf);
    buf[0] = '\n';
    check(buf, sizeof buf);
}
