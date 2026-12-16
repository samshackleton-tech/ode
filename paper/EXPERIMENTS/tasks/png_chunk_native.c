/* Validate the boundary, type, payload and checksum of one PNG chunk. */
#define NATIVE_SYM ode_c4ejjce32fbzjqna56cyj6qwudekgnryaubiu47d7dhlurxb6tca
#define MAX_SRC 256
#define OUT_BYTES 248
#include "codec_test.h"

static void big_endian(uint8_t *p, uint32_t x) {
    for (size_t i=0; i<4; ++i) p[i]=(uint8_t)(x >> (24 - 8*i));
}

/* Feed low bits first through the high end of the normal polynomial,
 * then reflect and complement the remainder. */
static uint32_t checksum(const uint8_t *data, size_t n) {
    uint32_t r = UINT32_MAX, v = 0;
    for (size_t i=0; i<n; ++i) {
        for (int j=0; j<8; ++j) {
            unsigned b = (r >> 31) ^ ((data[i] >> j) & 1);
            r = (r << 1) ^ (b ? 0x04c11db7u : 0u);
        }
    }
    for (int j=0; j<32; ++j) v = (v << 1) | ((r >> j) & 1);
    return ~v;
}

static void make(uint8_t *s, const char *name, size_t n) {
    big_endian(s,(uint32_t)n);
    memcpy(s+4,name,4);
    for (size_t i=0; i<n; ++i) s[i+8]=(uint8_t)(i*67 + n);
    big_endian(s+8+n,checksum(s+4,n+4));
}

static void examples(void) {
    uint8_t s[MAX_SRC] = {0};
    static const uint8_t iend[12] = {0,0,0,0,'I','E','N','D',0xae,0x42,0x60,0x82};
    make(s,"IEND",0);
    if (memcmp(s,iend,12)) abort();
    check(iend,12,12,iend+4,4);
    for (size_t n=0; n<=244; ++n) {
        make(s,n%2 ? "aaAa" : "IDAT",n);
        check(s,n+12,n+12,s+4,n+4);
        if (n < 244) check(s,256,n+12,s+4,n+4);
        s[8+n+(n%4)] ^= 1;
        check(s,n+12,0,NULL,0);
    }
    make(s,"tEXt",244);
    for (size_t n=0; n<256; ++n) check(s,n,0,NULL,0);
    for (size_t i=8; i<252; ++i) {
        s[i]^=128;
        check(s,256,0,NULL,0);
        s[i]^=128;
    }
    big_endian(s,245);
    check(s,256,0,NULL,0);
    big_endian(s,UINT32_MAX);
    check(s,256,0,NULL,0);
    static const char *const bad[] = {"aaaa", "tEX1", "1ABC", "A[BZ", "AB\0D", "ABZ\xff"};
    for (size_t i=0; i<sizeof bad / sizeof *bad; ++i) {
        make(s,bad[i],7);  /* Valid CRC over a forbidden type. */
        check(s,19,0,NULL,0);
    }
}
