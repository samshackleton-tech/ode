/* RFC 4648 vectors, encoded binary messages and malformed tails. */
#define NATIVE_SYM ode_qk7bawxh7mlkdcahqtud663bomtflaxnmg5vqrnpqns3kmlurevq
#define MAX_SRC 256
#define OUT_BYTES 192
#include "codec_test.h"

static const uint8_t alphabet[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/* Generate test inputs from known bytes with a bit queue, not a decoder. */
static size_t encode(uint8_t *out, const uint8_t *data, size_t n) {
    unsigned q = 0, bits = 0;
    size_t written = 0;
    for (size_t i = 0; i < n; ++i) {
        q = (q << 8) | data[i];
        bits += 8;
        while (bits >= 6) {
            bits -= 6;
            out[written++] = alphabet[(q >> bits) & 63];
        }
    }
    if (bits) out[written++] = alphabet[(q << (6-bits)) & 63];
    while (written % 4) out[written++] = '=';
    return written;
}

static void examples(void) {
    static const char *const good[] = {"", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"};
    for (size_t n = 0; n < 7; ++n) {
        check((const uint8_t *)good[n], strlen(good[n]), n, (const uint8_t *)"foobar", n);
    }
    static const char *const bad[] = {
        "A", "Zg", "Zg=", "Zg===", "=AAA", "A=AA", "AA=A", "A===", "====", "Zg==Zg==",
        "Zm8=AAAA", "Zh==", "Zm9=", "-___", "AA\r\n", " Zg=", "dGVzdA==\n", "dGVzdB=="
    };
    for (size_t i=0; i<sizeof bad / sizeof *bad; ++i)
        check((const uint8_t *)bad[i], strlen(bad[i]), 193, NULL, 0);
    uint8_t raw[OUT_BYTES], text[MAX_SRC];
    for (size_t i=0; i<sizeof raw; ++i) raw[i]=(uint8_t)(i*173 + 251);
    for (size_t n=1; n<=sizeof raw; ++n) {
        size_t len = encode(text, raw, n);
        check(text,len,n,raw,n);
        text[len-1]=0;
        check(text,len,193,NULL,0);
    }
    for (unsigned b=0; b<256; ++b) {
        if (b && strchr((const char *)alphabet, b)) continue;
        if (b == '=') continue;
        for (int i=0; i<4; ++i) {
            memcpy(text,"AAAA",4);
            text[i]=(uint8_t)b;
            check(text,4,193,NULL,0);
        }
    }
    for (size_t i=0; i<64; ++i) {
        uint8_t in[4]={'A', alphabet[i], '=', '='};
        if (i % 16) check(in,4,193,NULL,0);
        in[1]='A'; in[2]=alphabet[i];
        if (i % 4) check(in,4,193,NULL,0);
    }
}
