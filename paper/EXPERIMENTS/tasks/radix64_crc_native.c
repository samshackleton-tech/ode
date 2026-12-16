/* Encode known data, then change one item at a time. */
#define NATIVE_SYM ode_kf3m45x5dhu56naljmmwap4t326fqscilabi5azxx5fqxmd2uh7a
#define MAX_SRC 82
#define OUT_BYTES 57
#include "codec_test.h"

static const char table[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static uint32_t crc24(const uint8_t *p, size_t len) {
    uint32_t x = 0xb704ce;
    while (len--) {
        x ^= (uint32_t)*p++ << 16;
        for (int bit = 0; bit < 8; bit++) {
            x <<= 1;
            if (x & 0x1000000) x ^= 0x1864cfb;
        }
    }
    return x;
}

static void digits(uint8_t *out, uint32_t x) {
    for (int j = 3; j >= 0; --j) { out[j] = (uint8_t)table[x & 63]; x >>= 6; }
}

static size_t encode(uint8_t *out, const uint8_t *data, size_t n) {
    size_t end = 0;
    for (size_t i = 0; i < n; i += 3) {
        uint32_t word = (uint32_t)data[i] << 16;
        if (i+1 < n) word |= (uint32_t)data[i+1] << 8;
        if (i+2 < n) word |= data[i+2];
        digits(out+end,word);
        if (i+2 >= n) out[end+3] = '=';
        if (i+1 >= n) out[end+2] = '=';
        end += 4;
    }
    out[end++] = '\n'; out[end++] = '=';
    digits(out+end,crc24(data,n));
    return end+4;
}

static void reject(const uint8_t *s, size_t n) { check(s,n,58,NULL,0); }

static void examples(void) {
    uint8_t data[OUT_BYTES], text[MAX_SRC];
    const uint8_t *digits9 = (const uint8_t *)"123456789";
    if (crc24(digits9,9) != 0x21cf02) abort();
    check((const uint8_t *)"MTIzNDU2Nzg5\n=Ic8C",18,9,digits9,9);
    check((const uint8_t *)"\n=twTO",6,0,NULL,0);
    for (size_t i = 0; i < sizeof data; i++) data[i] = (uint8_t)(255-i*103);
    for (size_t n = 0; n <= sizeof data; ++n) {
        size_t len = encode(text,data,n);
        check(text,len,n,data,n);
        for (size_t i = 0; i < len; i++) {
            text[i] ^= 0x80; reject(text,len); text[i] ^= 0x80;
        }
        for (int bit = 0; bit < 24; bit++) {
            digits(text+len-4,crc24(data,n) ^ (1u<<bit));
            reject(text,len);
        }
        len = encode(text,data,n);
        if (n%3) {
            size_t j = len - (n%3 == 1 ? 9 : 8);
            const char *p = strchr(table,text[j]);
            for (int b = 1; b < (n%3 == 1 ? 16 : 4); ++b) {
                text[j] = (uint8_t)p[b];
                reject(text,len);
            }
        }
    }
    size_t len = encode(text,data,57);
    for (size_t i = 0; i < len; ++i) reject(text,i);
    for (unsigned b = 0; b <= 255; b++) {
        uint8_t octet = (uint8_t)b;
        len = encode(text,&octet,1);
        check(text,len,1,&octet,1);
        memmove(text+1,text,len);
        text[0] = ' '; reject(text,len+1);
        text[0] = '\n'; reject(text,len+1);
        memmove(text,text+1,len);
        text[len] = '\n'; reject(text,len+1);
        memmove(text+2,text+4,6); reject(text,8);
        len = encode(text,&octet,1);
        memmove(text+8,text+4,6); memcpy(text+4,"AAAA",4); reject(text,len+4);
    }
}
