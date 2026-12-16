/* Construct streams from known byte strings and independently perturb each field. */
#define NATIVE_SYM ode_tuofzn637td32weaxbb7rtz2g22oui4ijyxsjin45hy65pdv4dwq
#define MAX_SRC 256
#define OUT_BYTES 245
#include "codec_test.h"

static void put_header(uint8_t *s, unsigned cmf, unsigned flags) {
    s[0] = (uint8_t)cmf;
    s[1] = (uint8_t)(flags + (31 - ((cmf << 8) | flags) % 31) % 31);
}

static size_t block(uint8_t *s, const uint8_t *data, size_t n, int last, unsigned pad) {
    s[0] = (uint8_t)((pad << 3) | last);
    s[1] = (uint8_t)n; s[2] = (uint8_t)(n >> 8);
    s[3] = (uint8_t)~s[1]; s[4] = (uint8_t)~s[2];
    if (n) memcpy(s+5, data, n);
    return n+5;
}

/* At these lengths neither sum can overflow a 32-bit unsigned int. */
static void trailer(uint8_t *s, const uint8_t *data, size_t n) {
    uint32_t a = 1, b = 0;
    for (size_t i = 0; i < n; i++) { a += data[i]; b += a; }
    uint32_t adler = (b % 65521) * 65536 + a % 65521;
    for (int i = 3; i >= 0; i--) { s[i] = (uint8_t)adler; adler >>= 8; }
}

static void reject(const uint8_t *s, size_t n) { check(s,n,246,NULL,0); }

static void examples(void) {
    uint8_t s[MAX_SRC], data[OUT_BYTES];
    for (size_t i = 0; i < sizeof data; ++i) data[i] = (uint8_t)(i*157 + 89);
    put_header(s, 0x78, 0);
    for (size_t n = 0; n <= OUT_BYTES; n++) {
        size_t end = 2 + block(s+2, data, n, 1, (unsigned)n);
        trailer(s+end,data,n);
        check(s,end+4,n,data,n);
        s[5] ^= 1; reject(s,end+4); s[5] ^= 1;
        s[6] ^= 1; reject(s,end+4); s[6] ^= 1;
        s[end + n%4] ^= 1; reject(s,end+4); s[end + n%4] ^= 1;
    }
    for (size_t i = 0; i < MAX_SRC; i++) reject(s,i);
    size_t p = 2 + block(s+2, data, 5, 1, 0);
    trailer(s+p,data,5);
    for (unsigned cmf = 0; cmf < 256; cmf++) {
        for (unsigned f = 0; f < 8; f++) {
            put_header(s,cmf,f*32);
            if ((cmf & 0x8f) == 8 && !(f & 1)) check(s,p+4,5,data,5);
            else reject(s,p+4);
            s[1] ^= 1; reject(s,p+4);
        }
    }
    put_header(s,0x78,0x80);
    for (unsigned tag = 0; tag < 256; tag++) {
        s[2] = (uint8_t)tag;
        if ((tag & 7) == 1) check(s,p+4,5,data,5);
        else reject(s,p+4);
    }
    for (size_t split = 0; split <= 230; split++) {
        p = 2;
        p += block(s+p,data,split,0,3);
        p += block(s+p,data,0,0,31);
        p += block(s+p,data+split,230-split,1,1);
        trailer(s+p,data,230);
        check(s,p+4,230,data,230);
        s[p+4] = 0; reject(s,p+5);
        s[2] |= 1; reject(s,p+4); s[2] &= (uint8_t)~1;
        s[7+split+3] ^= 8; reject(s,p+4);
    }
    p = 2;
    for (int i = 0; i < 50; i++) p += block(s+p,NULL,0,i==49,(unsigned)i);
    trailer(s+p,NULL,0);
    check(s,p+4,0,NULL,0);
    s[p-5] ^= 1; reject(s,p+4);
    s[3] = s[4] = 255; s[5] = s[6] = 0; reject(s,p+4);
}
