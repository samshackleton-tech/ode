/* Build headers from paths and sizes, not from a second header parser. */
#define NATIVE_SYM ode_x5w2xjlt3kjw3tmt5qzxhsze7nvglwyqtv4mli5ptea2ogoqwcjq
#define MAX_SRC 512
#define OUT_BYTES 256
#include "codec_test.h"

static void seal(uint8_t *s) {
    memset(s+148,' ',8);
    unsigned sum = 0;
    for (size_t i = 0; i < 512; i++) sum += s[i];
    if (snprintf((char *)s+148,7,"%06o",sum) != 6) abort();
}

static void reject(uint8_t *s, size_t len) { check(s,len,UINT64_C(8589934592),NULL,0); }

static void make(uint8_t *s, size_t pre, size_t name, uint64_t size, unsigned type) {
    uint8_t path[256];
    size_t used = 0;
    memset(s,0,512);
    for (size_t i = 0; i < pre; i++) path[used++] = (uint8_t)('A' + i%26);
    if (pre) { memcpy(s+345,path,pre); path[used++] = '/'; }
    for (size_t i = 0; i < name; i++) path[used++] = (uint8_t)('a' + i%26);
    memcpy(s,path+used-name,name);
    memcpy(s+100,"0000644\0000000000\0000000000",24);
    if (snprintf((char *)s+124,12,"%011llo",(unsigned long long)size) != 11) abort();
    memcpy(s+136,"00000000000",12);
    s[156] = (uint8_t)type;
    memcpy(s+257,"ustar\00000",8);
    seal(s);
    check(s,512,size,path,used);
    /* Bytes after a terminator are part of the sum, not the path. */
    if (pre < 154) memset(s+346+pre,255,154-pre);
    if (name < 99) memset(s+name+1,254,99-name);
    memset(s+265,253,64);
    seal(s);
    check(s,512,size,path,used);
}

static void examples(void) {
    uint8_t s[512];
    for (size_t i = 0; i < 156; i++) {
        make(s,i,1+i%100,UINT64_C(8589934591)-i*63,'0');
        make(s,i,100,i == 0 ? 0 : UINT64_C(1) << (i%33),0);
    }
    make(s,155,100,UINT64_C(8589934591),'0');
    for (size_t len = 0; len < 512; len++) reject(s,len);
    for (size_t i = 0; i < 512; i++) {
        s[i] ^= 0x80; reject(s,512); s[i] ^= 0x80;
    }
    static const int fixed[] = {0,135,154,155,156,257,258,259,260,261,262,263,264};
    for (size_t i = 0; i < sizeof fixed/sizeof *fixed; i++) {
        make(s,11,33,1234567,'0');
        int pos = fixed[i];
        s[pos] = pos == 0 ? 0 : 'X';
        if (pos != 154 && pos != 155) seal(s);
        reject(s,512);
    }
    static const uint8_t bad[] = {'8','9','a',0,' ',0x80,255};
    for (size_t pos = 124; pos < 154; pos++) {
        if (pos >= 135 && pos < 148) continue;
        for (size_t i = 0; i < sizeof bad; i++) {
            make(s,0,1,0,0);
            s[pos] = bad[i];
            if (pos < 148) seal(s);
            reject(s,512);
        }
    }
    make(s,0,1,100,'0');
    s[0] = 0xff; seal(s);
    check(s,512,100,s,1);
    memset(s,0,512); reject(s,512);
}
