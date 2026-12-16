/* Encode the same scalar sequence in both formats. No decoder is needed here. */
#define NATIVE_SYM ode_o7ct6bl5kiwxeoe565qfkfryik5yqwiqgugyzoriodwpscp43bha
#define MAX_SRC 128
#define OUT_BYTES 256
#include "codec_test.h"

static size_t utf8(uint8_t *s, uint32_t v) {
    static const unsigned prefix[] = {0,0,0xc0,0xe0,0xf0};
    size_t n = v<=0x7f ? 1 : v<=0x7ff ? 2 : v<=0xffff ? 3 : 4;
    for (size_t i=n-1; i>0; --i) {
        s[i]=(uint8_t)(128 + v%64);
        v/=64;
    }
    s[0]=(uint8_t)(prefix[n] + v);
    return n;
}

static size_t utf16(uint8_t *s, uint32_t v) {
    if (v <= 0xffff) {
        s[0]=(uint8_t)v;
        s[1]=(uint8_t)(v >> 8);
        return 2;
    }
    v -= 0x10000;
    s[0]=(uint8_t)(v >> 10);
    s[1]=(uint8_t)(0xd8 | (v >> 18));
    s[2]=(uint8_t)v;
    s[3]=(uint8_t)(0xdc | ((v >> 8) & 3));
    return 4;
}

static void examples(void) {
    uint8_t s[MAX_SRC], out[OUT_BYTES];
    memset(s,0,sizeof s);
    check(s,0,0,NULL,0);
    for (unsigned i=0; i<256; ++i) {
        s[0]=(uint8_t)i;
        if (i < 128) check(s,1,1,s,1);  /* High byte and padding are zero. */
        else check(s,1,129,NULL,0);
    }
    static const uint32_t points[] = {0,1,0x7e,0x7f,0x80,0x81,0x7ff,0x800,0x20ac,
        0xd7ff,0xe000,0xfeff,0xfffe,0xffff,0x10000,0x1f600,0x40000,0x100000,0x10ffff};
    size_t n=0,k=0;
    for (size_t i=0; i<sizeof points/sizeof *points; ++i) {
        size_t bytes = utf8(s+n,points[i]);
        k += utf16(out+k,points[i]);
        check(s,n+bytes,k/2,out,k);
        for (size_t j=1; j<bytes; ++j) {
            check(s,n+j,129,NULL,0);
            uint8_t keep=s[n+j];
            s[n+j]='a';
            check(s,n+bytes,129,NULL,0);
            s[n+j]=keep;
        }
        n+=bytes;
    }
    for (size_t i=0; i<128; ++i) {
        s[i]=(uint8_t)i;
        utf16(out+i*2,(uint32_t)i);
    }
    check(s,128,128,out,256);
    s[127]=0xf0;
    check(s,128,129,NULL,0);
    for (size_t i=0; i<32; ++i) {
        utf8(s+4*i,0x10ffffu-(uint32_t)i);
        utf16(out+4*i,0x10ffffu-(uint32_t)i);
    }
    check(s,128,64,out,128);
    static const char *const bad[] = {
        "\xc0\x80", "\xc1\xbf", "\xe0\x80\x80", "\xe0\x9f\xbf", "\xed\xa0\x80", "\xed\xbf\xbf",
        "\xf0\x8f\xbf\xbf", "\xf4\x90\x80\x80", "\xf5\x80\x80\x80", "a\xed\xa0\x80\xed\xb0\x80",
        "a\xc2\xc2\xa0", "\xf8\x88\x80\x80\x80", "\x80\xbf", "\xe2\x82\xac\xff"
    };
    for (size_t i=0; i<sizeof bad / sizeof *bad; ++i)
        check((const uint8_t *)bad[i],strlen(bad[i]),129,NULL,0);
    for (unsigned lead=0xc2; lead<=0xf4; ++lead) {
        for (unsigned tail=0x80; tail<0xc0; tail+=7) {
            s[0]=(uint8_t)lead; s[1]=(uint8_t)tail; s[2]=0xa2; s[3]=0x94;
            size_t bytes=lead<0xe0 ? 2 : lead<0xf0 ? 3 : 4;
            uint32_t v=lead & (127u >> bytes);
            for (size_t j=1; j<bytes; ++j) v=v*64 + s[j]-128;
            if (v>0x10ffff || (v>=0xd800 && v<=0xdfff) ||
                (bytes==3 && v<0x800) || (bytes==4 && v<0x10000)) {
                check(s,bytes,129,NULL,0);
            } else {
                size_t len=utf16(out,v);
                check(s,bytes,len/2,out,len);
            }
        }
    }
}
