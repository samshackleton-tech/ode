/* Scalar reference for one BLAKE3 compression. No hash-tree policy here. */
#define NATIVE_SYM ode_gmea4ewtuecss5n6wg4ma6n7k7afftljzj5jd4megepzhwxkq53a
#define BLOCK_COMPRESSION
#include "codec_test.h"

static uint32_t load(const uint8_t *p) {
    return p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static uint32_t rotate(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void reference(uint8_t *out, const uint8_t *h, const uint8_t *m, uint64_t t, uint64_t control) {
    uint32_t v[16] = {0,0,0,0,0,0,0,0,0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                      (uint32_t)t,(uint32_t)(t >> 32),(uint32_t)control,(uint32_t)(control >> 32)};
    static const unsigned perm[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
    uint32_t words[16];
    for (int i = 0; i < 8; ++i) v[i] = load(h + 4*i);
    for (int i = 0; i < 16; ++i) words[i] = load(m + 4*i);
    for (int r = 0; r < 7; ++r) {
        for (int j = 0; j < 8; ++j) {
            int a = j % 4, stride = j / 4;
            int b = 4 + (a + stride) % 4, c = 8 + (a + 2*stride) % 4, d = 12 + (a + 3*stride) % 4;
            v[a] += v[b] + words[2*j];
            v[d] = rotate(v[d] ^ v[a], 16);
            v[c] += v[d];
            v[b] = rotate(v[b] ^ v[c], 12);
            v[a] += v[b] + words[2*j+1];
            v[d] = rotate(v[d] ^ v[a], 8);
            v[c] += v[d];
            v[b] = rotate(v[b] ^ v[c], 7);
        }
        uint32_t next[16];
        for (int k = 0; k < 16; ++k) next[k] = words[perm[k]];
        memcpy(words, next, sizeof words);
    }
    for (int i = 0; i < 16; ++i) {
        uint32_t w = v[i] ^ (i < 8 ? v[i+8] : load(h + 4*(i-8)));
        for (int j = 0; j < 4; ++j) out[4*i+j] = (uint8_t)(w >> (8*j));
    }
}

static void examples(void) {
    uint8_t in[192], copy[192], out[128], want[128];
    uint64_t x = 19;
    for (unsigned i = 0; i < 4096; ++i) {
        for (size_t j = 0; j < sizeof in; ++j) {
            x = x * UINT64_C(6364136223846793005) + 1;
            in[j] = (uint8_t)(x >> 56);
        }
        memcpy(copy, in, sizeof in);
        const uint8_t *m = in + (i % 64), *h = i % 3 ? in + 128 + i % 32 : m + i % 33;
        uint64_t t = i < 64 ? UINT64_MAX : i < 128 ? UINT32_MAX : x;
        uint64_t control = i < 256 ? ((uint64_t)i << 32) + 64 : x ^ (x >> 16);
        memset(out, 0x49, sizeof out);
        memset(want, 0x49, sizeof want);
        size_t p = i / 64;
        reference(want + p, h, m, t, control);
        g_fn(out + p, h, m, t, control);
        ++cases;
        if (memcmp(out, want, sizeof out) || memcmp(in, copy, sizeof in)) {
            fprintf(stderr, "compression mismatch at case %u\n", cases);
            exit(1);
        }
    }
}
