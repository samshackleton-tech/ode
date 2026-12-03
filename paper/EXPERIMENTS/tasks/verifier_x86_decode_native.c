#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef NATIVE_JIT_BIN
#include <errno.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
typedef uint64_t (*decode_fn_t)(const uint8_t *text, uint64_t n);
static size_t parse_entry_off(const char *s, size_t max_sz) {
    if (!s || !*s) { fprintf(stderr, "empty entry_off\n"); exit(2); }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || *end != '\0' || v >= (unsigned long long)max_sz) {
        fprintf(stderr, "invalid entry_off: %s (blob=%zu)\n", s, max_sz);
        exit(2);
    }
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((v & 3ULL) != 0) {
        fprintf(stderr, "misaligned arm64 entry_off: %llu\n", v);
        exit(2);
    }
#endif
    return (size_t)v;
}
static decode_fn_t load_jit(const char *path, const char *entry_str) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("fopen"); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0 || sz > (1L << 24)) { fprintf(stderr, "bad blob size: %ld\n", sz); exit(2); }
    if (fseek(f, 0, SEEK_SET) != 0) { perror("fseek"); exit(2); }
    size_t bsz = (size_t)sz;
    size_t entry_off = entry_str ? parse_entry_off(entry_str, bsz) : 0;
    uint8_t *tmp = (uint8_t *)malloc(bsz);
    if (!tmp) { perror("malloc"); exit(2); }
    if (fread(tmp, 1, bsz, f) != bsz) { perror("fread"); exit(2); }
    fclose(f);
    long ps_raw = sysconf(_SC_PAGESIZE);
    if (ps_raw <= 0) { fprintf(stderr, "bad pagesize\n"); exit(2); }
    size_t ps = (size_t)ps_raw;
    size_t psz = ((bsz + ps - 1u) / ps) * ps;
    if (psz < ps) psz = ps;
#ifdef __APPLE__
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, bsz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, bsz);
#else
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap"); exit(2); }
    memcpy(mem, tmp, bsz);
    if (mprotect(mem, psz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(2); }
#if defined(__GNUC__) || defined(__clang__)
    __builtin___clear_cache((char *)mem, (char *)mem + bsz);
#endif
#endif
    free(tmp);
    return (decode_fn_t)((uint8_t *)mem + entry_off);
}
#else
extern uint64_t ode_z74xjc4lqrzekgn5yikozjgtl5urlqasjamy3vm2r4la7avk3mla(const uint8_t *text, uint64_t n);
#endif

static uint32_t u32_le(const uint8_t *b, uint64_t off) {
    return (uint32_t)b[off] | ((uint32_t)b[off + 1] << 8)
         | ((uint32_t)b[off + 2] << 16) | ((uint32_t)b[off + 3] << 24);
}
static uint64_t jcc8_cond(uint8_t b) {
    switch (b) {
        case 0x72: return 0; case 0x73: return 1; case 0x76: return 2;
        case 0x77: return 3; case 0x74: return 4; case 0x75: return 5;
        default: return 6;
    }
}
static uint64_t jcc32_cond(uint8_t b) {
    switch (b) {
        case 0x82: return 0; case 0x83: return 1; case 0x86: return 2;
        case 0x87: return 3; case 0x84: return 4; case 0x85: return 5;
        default: return 6;
    }
}
static uint64_t rr_op(uint8_t b) {
    switch (b) {
        case 0x89: return 2; case 0x01: return 3; case 0x29: return 5;
        case 0x31: return 7; case 0x39: return 8; case 0x21: return 14;
        default: return 0;
    }
}
static uint64_t alu_ri_op(uint64_t ext) {
    switch (ext) {
        case 0: return 4; case 5: return 6; case 7: return 9; case 4: return 15;
        default: return 0;
    }
}
static uint64_t shift_ri_op(uint64_t ext) {
    if (ext == 4) return 16;
    if (ext == 5) return 17;
    return 0;
}
static uint64_t target_rel8(uint64_t next_pc, uint8_t rel, uint64_t n) {
    if (rel < 128) return (next_pc + rel < n) ? (next_pc + rel) : n;
    uint64_t back = 256u - rel;
    return (next_pc >= back) ? (next_pc - back) : n;
}
static uint64_t target_rel32(uint64_t next_pc, uint32_t rel, uint64_t n) {
    if (rel < 0x80000000u) return (next_pc + rel < n) ? (next_pc + rel) : n;
    uint64_t back = (uint64_t)(0x100000000ULL - rel);
    return (next_pc >= back) ? (next_pc - back) : n;
}

static uint64_t ref_ilen(const uint8_t *t, uint64_t pc, uint64_t n) {
    if (pc >= n) return 0;
    uint8_t b0 = t[pc];
    if (b0 == 0xC3 || b0 == 0x90) return 1;
    if (jcc8_cond(b0) < 6 || b0 == 0xEB) {
        if (pc + 2 <= n && target_rel8(pc + 2, t[pc + 1], n) < n) return 2;
        return 0;
    }
    if (b0 == 0xE9) {
        if (pc + 5 <= n && target_rel32(pc + 5, u32_le(t, pc + 1), n) < n) return 5;
        return 0;
    }
    if (b0 == 0x0F) {
        if (pc + 6 <= n && jcc32_cond(t[pc + 1]) < 6
            && target_rel32(pc + 6, u32_le(t, pc + 2), n) < n) return 6;
        return 0;
    }
    if (b0 == 0x48 || b0 == 0x49 || b0 == 0x4C || b0 == 0x4D) {
        if (pc + 3 > n || t[pc + 2] < 0xC0) return 0;
        uint8_t b1 = t[pc + 1], mrm = t[pc + 2];
        uint64_t dst = ((b0 & 1u) << 3) | (mrm & 7u);
        uint64_t ext = (mrm >> 3) & 7u;
        uint64_t rop = rr_op(b1);
        if (rop > 0) return (rop != 8 && dst == 4) ? 0 : 3;
        if (b0 != 0x48 && b0 != 0x49) return 0;
        if (b1 == 0xD1) return (shift_ri_op(ext) > 0 && dst != 4) ? 3 : 0;
        if (b1 == 0x83) {
            uint64_t aop = alu_ri_op(ext);
            if (pc + 4 <= n && aop > 0 && t[pc + 3] < 128 && (aop == 9 || dst != 4)) return 4;
            return 0;
        }
        if (b1 == 0xC1) {
            if (pc + 4 <= n && shift_ri_op(ext) > 0 && t[pc + 3] < 64 && dst != 4) return 4;
            return 0;
        }
        if (b1 == 0xC7) {
            if (pc + 7 <= n && ext == 0 && t[pc + 6] < 128 && dst != 4) return 7;
            return 0;
        }
        if (b1 == 0x81) {
            uint64_t aop = alu_ri_op(ext);
            if (pc + 7 <= n && aop > 0 && t[pc + 6] < 128 && (aop == 9 || dst != 4)) return 7;
            return 0;
        }
    }
    return 0;
}

static uint64_t ref_x86_decode_check(const uint8_t *t, uint64_t n) {
    uint8_t starts[257];
    memset(starts, 0, sizeof(starts));
    uint64_t pc = 0;
    while (pc < n) {
        uint64_t l = ref_ilen(t, pc, n);
        if (l == 0 || pc + l > n) return 0;
        starts[pc] = 1;
        pc += l;
    }
    uint64_t acc = 0;
    pc = 0;
    while (pc < n) {
        uint64_t l = ref_ilen(t, pc, n);
        uint8_t b0 = t[pc];
        uint64_t op = 0, dst = 0, src = 0, imm = 0;
        if (b0 == 0xC3) { op = 12; }
        else if (b0 == 0x90) { op = 13; }
        else if (jcc8_cond(b0) < 6) { op = 10; dst = jcc8_cond(b0); imm = target_rel8(pc + 2, t[pc + 1], n); }
        else if (b0 == 0xEB) { op = 11; imm = target_rel8(pc + 2, t[pc + 1], n); }
        else if (b0 == 0xE9) { op = 11; imm = target_rel32(pc + 5, u32_le(t, pc + 1), n); }
        else if (b0 == 0x0F) { op = 10; dst = jcc32_cond(t[pc + 1]); imm = target_rel32(pc + 6, u32_le(t, pc + 2), n); }
        else {
            uint8_t b1 = t[pc + 1], mrm = t[pc + 2];
            dst = ((b0 & 1u) << 3) | (mrm & 7u);
            uint64_t ext = (mrm >> 3) & 7u;
            if (rr_op(b1) > 0) {
                op = rr_op(b1);
                src = (((b0 >> 2) & 1u) << 3) | ext;
            } else if (b1 == 0xD1) {
                op = shift_ri_op(ext); imm = 1;
            } else if (b1 == 0x83) {
                op = alu_ri_op(ext); imm = t[pc + 3];
            } else if (b1 == 0xC1) {
                op = shift_ri_op(ext); imm = t[pc + 3];
            } else if (b1 == 0xC7) {
                op = 1; imm = u32_le(t, pc + 3);
            } else {
                op = alu_ri_op(ext); imm = u32_le(t, pc + 3);
            }
        }
        if ((op == 10 || op == 11) && (imm >= n || !starts[imm])) return 0;
        acc = (acc * 131ULL + pc * 31ULL + op * 17ULL + dst * 7ULL + src * 3ULL + imm) & 0xFFFFFFFFULL;
        pc += l;
    }
    return 1ULL + acc;
}

static uint64_t prng(uint64_t *s) {
    *s = *s * 6364136223846793005ULL + 1442695040888963407ULL;
    return (*s >> 32) ^ (*s & 0xFFFFFFFFULL);
}

static int hex_to_bytes(const char *hex, uint8_t *out) {
    size_t len = strlen(hex);
    for (size_t i = 0; i < len / 2; i++) {
        unsigned v = 0;
        sscanf(hex + 2 * i, "%2x", &v);
        out[i] = (uint8_t)v;
    }
    return (int)(len / 2);
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc < 2) { fprintf(stderr, "usage: %s <raw.bin> [entry_off]\n", argv[0]); return 2; }
    decode_fn_t fn = load_jit(argv[1], (argc >= 3) ? argv[2] : NULL);
#else
    (void)argc; (void)argv;
    uint64_t (*fn)(const uint8_t *, uint64_t) = ode_z74xjc4lqrzekgn5yikozjgtl5urlqasjamy3vm2r4la7avk3mla;
#endif
    int passed = 0, total = 0;

    /* Known-answer tests: real core/asm.py machine code + 14 adversarial attacks */
    const struct { const char *name; const char *hex; uint64_t expect_fixed; int check_fixed; } cases[] = {
        {"empty",            "", 1ULL, 1},
        {"single_ret",       "c3", 0, 0},
        {"real_asm_loop",    "4839f173064883c101ebf5c3", 805586379ULL, 1},
        {"real_asm_mixed",   "48c7c00000000049c7c0a08601004981c12c0100004983ea104d31e348c1e00349d1e84d39c8750190c3", 1681197230ULL, 1},
        {"real_rel32_fwd",   "0f8405000000e900000000c3", 3637499ULL, 1},
        {"real_rel32_bwd",   "900f85f9ffffffe9f4ffffffc3", 0, 0},
        {"cmp_rsp_rr_ok",    "4839c4c3", 0, 0},
        {"cmp_rsp_ri8_ok",   "4883fc10c3", 0, 0},
        {"cmp_rsp_ri32_ok",  "4881fc00010000c3", 0, 0},
        {"and_rr_ri_ok",     "4d21f84983e07f4881e0ff000000c3", 0, 0},
        {"r12_write_ok",     "4989c44983c40849c7c40100000049d1e4c3", 0, 0},
        {"jmp_to_zero_ok",   "90ebfdc3", 0, 0},
        {"fwd_jcc8_ok",      "740190c3", 0, 0},
        {"atk_target_eq_n",  "eb00", 0ULL, 1},
        {"atk_mid_jmp8_fwd", "eb0148c7c000000000c3", 0ULL, 1},
        {"atk_mid_jcc32",    "0f84010000004d01c8c3", 0ULL, 1},
        {"atk_mid_jmp8_bwd", "4889f8ebfcc3", 0ULL, 1},
        {"atk_write_rsp_83", "4883c408c3", 0ULL, 1},
        {"atk_write_rsp_rr", "4889c4c3", 0ULL, 1},
        {"atk_write_rsp_d1", "48d1e4c3", 0ULL, 1},
        {"atk_write_rsp_c7", "48c7c400000000c3", 0ULL, 1},
        {"atk_trunc_c7",     "48c7c0010203", 0ULL, 1},
        {"atk_trunc_jcc32",  "0f84000000", 0ULL, 1},
        {"atk_oob_fwd",      "eb05c3", 0ULL, 1},
        {"atk_oob_bwd",      "ebf0c3", 0ULL, 1},
        {"atk_mem_modrm",    "488900c3", 0ULL, 1},
        {"atk_neg_imm8",     "4883c080c3", 0ULL, 1},
        {"atk_neg_imm32",    "48c7c000000080c3", 0ULL, 1},
        {"atk_shift_64",     "48c1e040c3", 0ULL, 1},
        {"atk_int3",         "ccc3", 0ULL, 1},
    };
    uint8_t buf[256];
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        int n = hex_to_bytes(cases[i].hex, buf);
        uint64_t ref = ref_x86_decode_check(buf, (uint64_t)n);
        uint64_t got = fn(buf, (uint64_t)n);
        total++;
        if (cases[i].check_fixed && ref != cases[i].expect_fixed) {
            fprintf(stderr, "REF_BUG %s: ref=%llu expect=%llu\n",
                    cases[i].name, (unsigned long long)ref, (unsigned long long)cases[i].expect_fixed);
            return 1;
        }
        if (got != ref) {
            fprintf(stderr, "FAIL %s (n=%d): got=%llu ref=%llu\n",
                    cases[i].name, n, (unsigned long long)got, (unsigned long long)ref);
            return 1;
        }
        passed++;
    }

    /* Max-length 256-byte valid program */
    memset(buf, 0x90, 255);
    buf[255] = 0xC3;
    total++;
    if (fn(buf, 256) != ref_x86_decode_check(buf, 256)) {
        fprintf(stderr, "FAIL max_256\n");
        return 1;
    }
    passed++;

    /* 64 randomized valid variable-length programs + 32 single-byte mutated streams */
    uint64_t st = 0xC0DE56789ABCDEF1ULL;
    const uint8_t jcc8_ops[6] = {0x72, 0x73, 0x76, 0x77, 0x74, 0x75};
    const uint8_t jcc32_ops[6] = {0x82, 0x83, 0x86, 0x87, 0x84, 0x85};
    const uint8_t rr_ops[6] = {0x89, 0x01, 0x29, 0x31, 0x39, 0x21};
    const uint8_t alu_exts[4] = {0, 4, 5, 7};
    for (int t = 0; t < 64; t++) {
        uint64_t target_len = 8 + (prng(&st) % 240);
        uint64_t offs[256];
        int n_ins = 0;
        uint64_t pc = 0;
        while (pc + 7 < target_len) {
            offs[n_ins++] = pc;
            uint64_t k = prng(&st) % 10;
            uint64_t dst = prng(&st) % 16;
            if (dst == 4) dst = 5;
            uint64_t src = prng(&st) % 16;
            if (k == 0) { buf[pc++] = 0x90; }
            else if (k == 1) { buf[pc++] = 0xC3; }
            else if (k == 2) {
                buf[pc] = (uint8_t)(0x48 | ((src >> 3) << 2) | (dst >> 3));
                buf[pc + 1] = rr_ops[prng(&st) % 6];
                buf[pc + 2] = (uint8_t)(0xC0 | ((src & 7) << 3) | (dst & 7));
                pc += 3;
            } else if (k == 3) {
                buf[pc] = (uint8_t)(0x48 | (dst >> 3));
                buf[pc + 1] = 0xD1;
                buf[pc + 2] = (uint8_t)(0xC0 | ((4 + (prng(&st) & 1)) << 3) | (dst & 7));
                pc += 3;
            } else if (k == 4) {
                buf[pc] = (uint8_t)(0x48 | (dst >> 3));
                buf[pc + 1] = 0x83;
                buf[pc + 2] = (uint8_t)(0xC0 | (alu_exts[prng(&st) % 4] << 3) | (dst & 7));
                buf[pc + 3] = (uint8_t)(prng(&st) & 127);
                pc += 4;
            } else if (k == 5) {
                buf[pc] = (uint8_t)(0x48 | (dst >> 3));
                buf[pc + 1] = 0xC1;
                buf[pc + 2] = (uint8_t)(0xC0 | ((4 + (prng(&st) & 1)) << 3) | (dst & 7));
                buf[pc + 3] = (uint8_t)(prng(&st) & 63);
                pc += 4;
            } else if (k == 6) {
                buf[pc] = (uint8_t)(0x48 | (dst >> 3));
                buf[pc + 1] = 0xC7;
                buf[pc + 2] = (uint8_t)(0xC0 | (dst & 7));
                uint32_t imm = (uint32_t)(prng(&st) & 0x7FFFFFFFu);
                buf[pc + 3] = (uint8_t)imm; buf[pc + 4] = (uint8_t)(imm >> 8);
                buf[pc + 5] = (uint8_t)(imm >> 16); buf[pc + 6] = (uint8_t)(imm >> 24);
                pc += 7;
            } else if (k == 7) {
                buf[pc] = (uint8_t)(0x48 | (dst >> 3));
                buf[pc + 1] = 0x81;
                buf[pc + 2] = (uint8_t)(0xC0 | (alu_exts[prng(&st) % 4] << 3) | (dst & 7));
                uint32_t imm = (uint32_t)(prng(&st) & 0x7FFFFFFFu);
                buf[pc + 3] = (uint8_t)imm; buf[pc + 4] = (uint8_t)(imm >> 8);
                buf[pc + 5] = (uint8_t)(imm >> 16); buf[pc + 6] = (uint8_t)(imm >> 24);
                pc += 7;
            } else if (k == 8 && n_ins > 1) {
                uint64_t tgt = offs[prng(&st) % (uint64_t)(n_ins - 1)];
                int32_t d = (int32_t)tgt - (int32_t)(pc + 2);
                if (d >= -128 && d <= 127) {
                    buf[pc] = (prng(&st) & 1) ? 0xEB : jcc8_ops[prng(&st) % 6];
                    buf[pc + 1] = (uint8_t)(d & 0xFF);
                    pc += 2;
                } else {
                    buf[pc] = 0xE9;
                    int32_t d32 = (int32_t)tgt - (int32_t)(pc + 5);
                    uint32_t u = (uint32_t)d32;
                    buf[pc + 1] = (uint8_t)u; buf[pc + 2] = (uint8_t)(u >> 8);
                    buf[pc + 3] = (uint8_t)(u >> 16); buf[pc + 4] = (uint8_t)(u >> 24);
                    pc += 5;
                }
            } else if (k == 9 && n_ins > 1) {
                uint64_t tgt = offs[prng(&st) % (uint64_t)(n_ins - 1)];
                int32_t d32 = (int32_t)tgt - (int32_t)(pc + 6);
                uint32_t u = (uint32_t)d32;
                buf[pc] = 0x0F;
                buf[pc + 1] = jcc32_ops[prng(&st) % 6];
                buf[pc + 2] = (uint8_t)u; buf[pc + 3] = (uint8_t)(u >> 8);
                buf[pc + 4] = (uint8_t)(u >> 16); buf[pc + 5] = (uint8_t)(u >> 24);
                pc += 6;
            } else {
                buf[pc++] = 0x90;
            }
        }
        buf[pc++] = 0xC3;
        uint64_t ref = ref_x86_decode_check(buf, pc);
        uint64_t got = fn(buf, pc);
        total++;
        if (ref == 0 || got != ref) {
            fprintf(stderr, "FAIL rand_valid %d (len=%llu): got=%llu ref=%llu\n",
                    t, (unsigned long long)pc, (unsigned long long)got, (unsigned long long)ref);
            return 1;
        }
        passed++;
        if (t < 32) {
            uint64_t idx = prng(&st) % pc;
            uint64_t bit = prng(&st) & 7u;
            buf[idx] ^= (uint8_t)(1u << bit);
            uint64_t r2 = ref_x86_decode_check(buf, pc);
            uint64_t g2 = fn(buf, pc);
            total++;
            if (g2 != r2) {
                fprintf(stderr, "FAIL rand_mut %d: got=%llu ref=%llu\n",
                        t, (unsigned long long)g2, (unsigned long long)r2);
                return 1;
            }
            passed++;
        }
    }

    printf("NATIVE_PASS %d/%d\n", passed, total);
    return 0;
}
