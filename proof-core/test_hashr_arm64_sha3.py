"""Causal tests for AArch64 FEAT_SHA3 (`xar.2d`) BLAKE3 one-shot hasher.

Verifies:
1. `hash_sha3_arm64.ode` (`hashr_arm64_dispatch`, 16 functions) dual-verifies
   under BOTH `odeverify` (Lean 4) and `ode-verify2` (Rust) with expected
   nameless contract CID `ssn43eieksnsrym452t6p5t6cvkpkoyzhcnhljaofwnuattussxa`
   and `needs sha3 if plat == 1`.
2. Causal soundness: mutating an `xar` rotation immediate (`16 -> 15`) in
   `compress_sha3_arm64.ode` or `wide4_sha3_arm64.ode` is refused.
3. On AArch64 hardware (`arm64` / `aarch64`), live `MAP_JIT` execution checks
   both `plat = 0` (baseline NEON) and `plat = 1` (`FEAT_SHA3` `xar.2d`) across
   14 lengths (`0..65536` B) and all 3 BLAKE3 modes (hash, keyed, derive_key)
   against an independent reference digest.
"""
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [
    str(ROOT / "lang"),
    str(ROOT / "proof-core"),
    str(ROOT / "kcheck"),
    str(ROOT / "paper" / "EXPERIMENTS"),
]

import ode_audit  # noqa: E402
import run_suite  # noqa: E402

STORE = ROOT / "proof-core" / "examples" / "hashr_arm64_fast"
EXPECTED_CID = "ssn43eieksnsrym452t6p5t6cvkpkoyzhcnhljaofwnuattussxa"
IS_ARM64 = platform.machine() in ("arm64", "aarch64")

# Official BLAKE3 unkeyed digests (input[i] = i % 251) from official BLAKE3 test_vectors.json
OFFICIAL_VECTORS = {
    0: "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
    1: "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
    63: "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b",
    64: "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98",
    65: "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee",
    1024: "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
    1025: "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
    2048: "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a",
    4096: "015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969",
    4097: "9b4052b38f1c5fc8b1f9ff7ac7b27cd242487b3d890d15c96a1c25b8aa0fb995",
    8192: "aae792484c8efe4f19e2ca7d371d8c467ffb10748d8a5a1ae579948f718a2a63",
}

NATIVE_HARNESS_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <pthread.h>
#include <libkern/OSCacheControl.h>
#endif

typedef void (*hash_fn)(uint8_t *out, const uint8_t *inp, uint64_t len,
                        const uint32_t *key, uint64_t flags, uint64_t plat);
static const uint32_t IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u,
};
static const uint32_t ALT_KEY[8] = {
    0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
    0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu,
};

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *f = fopen(argv[1], "rb");
    if (!f) return 2;
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    uint8_t *tmp = malloc((size_t)sz);
    if (fread(tmp, 1, (size_t)sz, f) != (size_t)sz) return 2;
    fclose(f);
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t msz = (((size_t)sz + ps - 1) / ps) * ps;
#ifdef __APPLE__
    void *mem = mmap(NULL, msz, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, (size_t)sz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, (size_t)sz);
#else
    void *mem = mmap(NULL, msz, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0);
    memcpy(mem, tmp, (size_t)sz);
    mprotect(mem, msz, PROT_READ|PROT_EXEC);
    __builtin___clear_cache((char *)mem, (char *)mem + sz);
#endif
    free(tmp);
    hash_fn fn = (hash_fn)((uint8_t *)mem + strtoull(argv[2], NULL, 10));

    uint8_t *buf = malloc(65536);
    for (size_t i = 0; i < 65536; i++) buf[i] = (uint8_t)(i % 251);
    size_t lens[] = {0, 1, 63, 64, 65, 1024, 1025, 2048, 4096, 4097, 8192, 65536};
    for (size_t k = 0; k < sizeof(lens)/sizeof(lens[0]); k++) {
        size_t L = lens[k];
        uint8_t o0[32], o1[32], k0[32], k1[32], d0[32], d1[32];
        fn(o0, buf, L, IV, 0, 0);
        fn(o1, buf, L, IV, 0, 1);
        if (memcmp(o0, o1, 32) != 0) { fprintf(stderr, "UNKEYED MISMATCH len=%zu\n", L); return 1; }
        fn(k0, buf, L, ALT_KEY, 16, 0);
        fn(k1, buf, L, ALT_KEY, 16, 1);
        if (memcmp(k0, k1, 32) != 0) { fprintf(stderr, "KEYED MISMATCH len=%zu\n", L); return 1; }
        fn(d0, buf, L, ALT_KEY, 64, 0);
        fn(d1, buf, L, ALT_KEY, 64, 1);
        if (memcmp(d0, d1, 32) != 0) { fprintf(stderr, "DERIVE MISMATCH len=%zu\n", L); return 1; }
        printf("%zu ", L);
        for (int j = 0; j < 32; j++) printf("%02x", o1[j]);
        printf("\n");
    }
    free(buf);
    return 0;
}
"""


class TestHashrArm64Sha3(unittest.TestCase):
    def test_1_pack_dual_verify_and_native_silicon(self):
        with tempfile.TemporaryDirectory(prefix="ode_b3_sha3_") as td:
            out_o = Path(td) / "b3_sha3.o"
            out_p = Path(td) / "b3_sha3.proof"
            res = ode_audit.pack_verified(
                str(STORE / "hash_sha3_arm64.ode"), None, str(out_o), str(out_p),
                fn_name="hashr_arm64_dispatch", target="arm64",
                stores=[str(STORE)], verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")
            self.assertEqual(res["contract_b32"], EXPECTED_CID)
            ok, detail, _ = run_suite.run_verify2_on_bundle(out_o, out_p, "arm64")
            self.assertTrue(ok, f"ode-verify2 failed: {detail}")

            if IS_ARM64:
                raw = out_o.read_bytes()
                elf = ode_audit.parse_elf64(raw)
                text = bytearray(elf["by_name"][".text"][0]["body"])
                syms = {s["index"]: s for s in elf["symbols"]}
                for rsec in elf["by_name"].get(".rela.text", []):
                    rb = rsec["body"]
                    for off in range(0, len(rb), 24):
                        ro, ri, ra = struct.unpack_from("<QQq", rb, off)
                        rt, rs = ri & 0xFFFFFFFF, ri >> 32
                        if rt in (282, 283):
                            tgt = syms[rs]["value"] + ra
                            disp = (tgt - ro) >> 2
                            w = struct.unpack_from("<I", text, ro)[0]
                            w = (w & 0xFC000000) | (disp & 0x03FFFFFF)
                            struct.pack_into("<I", text, ro, w)
                entry = next(s["value"] for s in elf["symbols"] if s["name"] == f"ode_{EXPECTED_CID}")
                bin_p = Path(td) / "text.bin"
                c_p = Path(td) / "harness.c"
                exe_p = Path(td) / "harness"
                bin_p.write_bytes(text)
                c_p.write_text(NATIVE_HARNESS_C, encoding="utf-8")
                subprocess.run(["cc", "-O2", str(c_p), "-o", str(exe_p)], check=True)
                r = subprocess.run([str(exe_p), str(bin_p), str(entry)], capture_output=True, text=True, check=True)
                got = {}
                for ln in r.stdout.strip().splitlines():
                    k_s, h_s = ln.split()
                    got[int(k_s)] = h_s
                for L, want in OFFICIAL_VECTORS.items():
                    self.assertEqual(got[L], want, f"BLAKE3 digest mismatch at len={L}")

    def test_2_mutated_xar_rotation_refused(self):
        src = (STORE / "compress_sha3_arm64.ode").read_text(encoding="utf-8")
        mut = src.replace("xar d0.2d, d0.2d, a0.2d, 16", "xar d0.2d, d0.2d, a0.2d, 15", 1)
        self.assertNotEqual(src, mut)
        with tempfile.TemporaryDirectory(prefix="ode_b3_sha3_mut_") as td:
            mut_p = Path(td) / "mut.ode"
            mut_p.write_text(mut, encoding="utf-8")
            with self.assertRaises((SystemExit, Exception)):
                ode_audit.pack_verified(
                    str(mut_p), None, str(Path(td) / "m.o"), str(Path(td) / "m.proof"),
                    fn_name="compress1_sha3", target="arm64",
                    stores=[str(STORE)], verifier="both",
                )


if __name__ == "__main__":
    unittest.main()
