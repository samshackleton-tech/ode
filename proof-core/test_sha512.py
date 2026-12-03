#!/usr/bin/env python3
"""Causal test suite for constant-time FIPS 180-4 SHA-512 (`paper/EXPERIMENTS/tasks/sha512_*.ode`).

Verifies full variable-length NIST FIPS 180-4 SHA-512 (`0..1024` bytes, `trace depends on mn`,
`needs none`) across BOTH x86-64 and AArch64:
  1. Confirms `sha512_spec.ode` BLAKE3 digest and `sha512.json` `contract_header` canonicalize
     to `EXPECTED_SHA512_CONTRACT` on both architectures.
  2. Packs and dual-verifies (`odeverify` + `ode-verify2` = `shown`) on BOTH x86-64 and AArch64
     in parallel with identical nameless contract ID and 100% `.text` coverage (0 hooks, 0 undefs).
  3. Runs real-silicon tests:
       - `sha512_native.c` (`NATIVE_PASS 42/42`: NIST FIPS 180-4 KATs `""`, `"abc"`, 112-byte
         two-block vector, 35-length padding/block boundary sweep `0..1024`, extremal all-0/all-FF
         payloads, input-immutability and out-of-bounds guard canaries), compiled with
         `-Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all` on Linux x86-64 and via
         validated ELF64 relocation + `MAP_JIT` on Apple Silicon;
       - 120-message differential cross-check covering boundary lengths `0..1024` against
         Python `hashlib.sha512` (and OpenSSL `EVP_sha512` on Linux x86-64 when available).
"""
import concurrent.futures
import hashlib
import json
import os
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LANG = ROOT / "lang"
KCHECK = ROOT / "kcheck"
EXP = ROOT / "paper" / "EXPERIMENTS"
TASKS = EXP / "tasks"

for p in (HERE, LANG, KCHECK, EXP):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import ode_audit
import ode_canon
import ode_unified
import run_suite

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
IS_MAC_ARM = platform.system() == "Darwin" and platform.machine() in ("arm64", "aarch64")

EXPECTED_SPEC_HASH = "xxsqe2it33qb3v4qoednescqtn6rwgb5yo7at4qhwtwq5e7yycca"
EXPECTED_SHA512_CONTRACT = "kkbh2tbjil6zucsdb5h7i3lv2jeyi5i3obinmcu46urupgot2h7a"


def _pack_arch(args):
    src_path, entry_fn, arch, out_o, out_p = args
    r = ode_audit.pack_verified(
        str(src_path),
        fn_name=entry_fn,
        target=arch,
        c_abi=True,
        stores=(str(TASKS),),
        out_obj=str(out_o),
        out_proof=str(out_p),
        verifier="both",
    )
    return arch, out_o, r


def _build_hashlib_vectors_bin(vec_p):
    """Build deterministic 120-message binary vector file cross-checked against Python hashlib.sha512."""
    rng = 0xDEADBEEF512
    buf = bytearray(struct.pack("<I", 120))
    for t in range(120):
        if t < 20:
            mlen = t
        elif t < 40:
            mlen = 104 + (t - 20)
        elif t < 60:
            mlen = 232 + (t - 40)
        elif t == 119:
            mlen = 1024
        else:
            rng = (rng * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            mlen = (rng >> 48) % 1025
        mb = bytearray(mlen)
        for j in range(mlen):
            rng = (rng * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            mb[j] = (rng >> 56) & 0xFF
        buf.extend(struct.pack("<I", mlen))
        buf.extend(mb)
        buf.extend(hashlib.sha512(bytes(mb)).digest())
    vec_p.write_bytes(bytes(buf))


class TestSha512Fips180(unittest.TestCase):
    def test_sha512_dual_verify_native_and_differential(self):
        task_path = TASKS / "sha512.json"
        with open(task_path, "r", encoding="utf-8") as f:
            task = json.load(f)

        # 1. Task JSON schema validation + path resolution + spec digest + contract_header check
        for req_key in (
            "id", "title", "spec_file", "spec_basename", "reference_solution",
            "entry_fn", "expected_contract_id", "native_harness", "contract_header",
        ):
            self.assertIn(req_key, task, f"missing required task key {req_key}")
            self.assertTrue(isinstance(task[req_key], str) and task[req_key].strip())

        spec_path = ROOT / task["spec_file"]
        ref_path = ROOT / task["reference_solution"]
        native_c = ROOT / task["native_harness"]
        entry_fn = task["entry_fn"]
        self.assertEqual(spec_path.name, task["spec_basename"])
        self.assertEqual(entry_fn, "sha512_hash")
        self.assertEqual(ode_unified.module_hash_file(str(spec_path)), EXPECTED_SPEC_HASH)
        self.assertEqual(task["expected_contract_id"], EXPECTED_SHA512_CONTRACT)
        for arch in ("x86_64", "arm64"):
            stub = task["contract_header"] + "{\n    for i in 0..64 { out[i] := 0 }\n}\n"
            res_hdr = ode_canon.canonicalize_ode(stub, entry_fn, target=arch, stores=(str(TASKS),))
            self.assertEqual(res_hdr["contract_id"], EXPECTED_SHA512_CONTRACT, f"contract_header mismatch on {arch}")

        # 2. Dual-verify (`odeverify` + `ode-verify2` = `shown`) on x86_64 and arm64 in parallel
        with tempfile.TemporaryDirectory(prefix="ode_sha512_") as td:
            td_p = Path(td)
            jobs = [
                (ref_path, entry_fn, "x86_64", td_p / "sha512_x86_64.o", td_p / "sha512_x86_64.proof"),
                (ref_path, entry_fn, "arm64", td_p / "sha512_arm64.o", td_p / "sha512_arm64.proof"),
            ]
            objs, covs = {}, {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                for arch, out_o, res in pool.map(_pack_arch, jobs):
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_SHA512_CONTRACT)
                    self.assertEqual(res["symbol"], f"ode_{EXPECTED_SHA512_CONTRACT}")
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    self.assertEqual(res["coverage"]["undef_symbols"], 0)
                    self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
                    self.assertEqual(res["coverage"]["code_bytes"], res["coverage"]["text_bytes"])
                    objs[arch] = out_o
                    covs[arch] = res["coverage"]

            print(
                f"sha512_pack: x86_64={covs['x86_64']['functions']} fns / {covs['x86_64']['instructions']} insns "
                f"({covs['x86_64']['code_bytes']} B), arm64={covs['arm64']['functions']} fns / "
                f"{covs['arm64']['instructions']} insns ({covs['arm64']['code_bytes']} B), "
                f"contract={EXPECTED_SHA512_CONTRACT}",
                file=sys.stderr,
            )

            # 3. Real-silicon execution + mandatory 120-msg Python hashlib.sha512 cross-check
            vec_p = td_p / "vecs.bin"
            _build_hashlib_vectors_bin(vec_p)
            sym = f"ode_{EXPECTED_SHA512_CONTRACT}"

            if IS_LINUX_X86:
                st, out = run_suite.run_native_test(objs["x86_64"], task, "x86_64", None)
                self.assertEqual(st, "pass", out)
                self.assertIn("NATIVE_PASS 42/42", out)

                # Direct link under -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all
                ub_exe = td_p / "sha512_ubsan"
                subprocess.run(
                    ["cc", "-O2", "-Wall", "-Wextra", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                     str(native_c), str(objs["x86_64"]), "-o", str(ub_exe)],
                    check=True,
                )
                r_ub = subprocess.run([str(ub_exe)], capture_output=True, text=True, check=True)
                self.assertIn("NATIVE_PASS 42/42", r_ub.stdout)

                # Mandatory 120-message Python hashlib.sha512 cross-check on x86-64 Linux
                hl_c = td_p / "sha512_hl_x86.c"
                hl_exe = td_p / "sha512_hl_x86"
                hl_c.write_text(f"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void {sym}(uint8_t out[64], const uint8_t *msg, uint64_t mn);

int main(int argc, char **argv) {{
    if (argc != 2) return 2;
    FILE *vec = fopen(argv[1], "rb");
    if (!vec) return 2;
    uint32_t n = 0;
    if (fread(&n, 4, 1, vec) != 1) {{ fclose(vec); return 2; }}
    uint8_t msg[1024], want[64], got[64];
    for (uint32_t i = 0; i < n; i++) {{
        uint32_t mlen = 0;
        if (fread(&mlen, 4, 1, vec) != 1 || mlen > 1024) {{ fclose(vec); return 2; }}
        if (mlen > 0 && fread(msg, 1, mlen, vec) != mlen) {{ fclose(vec); return 2; }}
        if (fread(want, 1, 64, vec) != 64) {{ fclose(vec); return 2; }}
        {sym}(got, msg, (uint64_t)mlen);
        if (memcmp(got, want, 64) != 0) {{
            fprintf(stderr, "HASHLIB MISMATCH at i=%u len=%u\\n", i, mlen);
            fclose(vec);
            return 1;
        }}
    }}
    fclose(vec);
    printf("HASHLIB_SHA512_PASS %u/%u\\n", n, n);
    return 0;
}}
""", encoding="utf-8")
                subprocess.run(["cc", "-O2", "-Wall", "-Wextra", str(hl_c), str(objs["x86_64"]), "-o", str(hl_exe)], check=True)
                r_hl = subprocess.run([str(hl_exe), str(vec_p)], capture_output=True, text=True, check=True)
                self.assertIn("HASHLIB_SHA512_PASS 120/120", r_hl.stdout)
                print(r_hl.stdout.strip(), file=sys.stderr)

                # Probe OpenSSL availability separately; if available, run mandatory 120-msg EVP_sha512 check
                probe_c = td_p / "probe_ossl.c"
                probe_exe = td_p / "probe_ossl"
                probe_c.write_text("#include <openssl/evp.h>\nint main(void){ return EVP_sha512() == 0; }\n", encoding="utf-8")
                has_ossl = subprocess.run(
                    ["cc", str(probe_c), "-lcrypto", "-o", str(probe_exe)],
                    capture_output=True, text=True,
                ).returncode == 0
                if has_ossl:
                    diff_c = td_p / "sha512_diff.c"
                    diff_exe = td_p / "sha512_diff"
                    diff_c.write_text(f"""
#include <openssl/evp.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void {sym}(uint8_t out[64], const uint8_t *msg, uint64_t mn);

int main(void) {{
    uint64_t rng = 0xDEADBEEF512ULL;
    int n = 120;
    for (int t = 0; t < n; t++) {{
        size_t len;
        if (t < 20) len = (size_t)t;
        else if (t < 40) len = (size_t)(104 + (t - 20));
        else if (t < 60) len = (size_t)(232 + (t - 40));
        else if (t == 119) len = 1024;
        else {{
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            len = (size_t)((rng >> 48) % 1025u);
        }}
        uint8_t msg[1024], got[64], want[64];
        for (size_t i = 0; i < len; i++) {{
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            msg[i] = (uint8_t)(rng >> 56);
        }}
        unsigned int out_len = 0;
        if (EVP_Digest(msg, len, want, &out_len, EVP_sha512(), NULL) != 1 || out_len != 64) {{
            fprintf(stderr, "OpenSSL EVP_Digest failed at t=%d\\n", t);
            return 2;
        }}
        {sym}(got, msg, (uint64_t)len);
        if (memcmp(got, want, 64) != 0) {{
            fprintf(stderr, "OPENSSL MISMATCH at t=%d len=%zu\\n", t, len);
            return 1;
        }}
    }}
    printf("OPENSSL_SHA512_PASS %d/%d\\n", n, n);
    return 0;
}}
""", encoding="utf-8")
                    subprocess.run(
                        ["cc", "-O2", "-Wall", "-Wextra", str(diff_c), str(objs["x86_64"]), "-lcrypto", "-o", str(diff_exe)],
                        check=True,
                    )
                    r_diff = subprocess.run([str(diff_exe)], capture_output=True, text=True, check=True)
                    self.assertIn("OPENSSL_SHA512_PASS 120/120", r_diff.stdout)
                    print(r_diff.stdout.strip(), file=sys.stderr)
            elif IS_MAC_ARM:
                st, out = run_suite.run_native_test(objs["arm64"], task, "arm64", None)
                self.assertEqual(st, "pass", out)
                self.assertIn("NATIVE_PASS 42/42", out)

                # Mandatory 120-message Python hashlib.sha512 cross-check via strict validated MAP_JIT
                from test_mlkem_ring import _extract_relocated_arm64_text
                code_bytes, entry_off = _extract_relocated_arm64_text(objs["arm64"], sym)
                bin_p = td_p / "sha512_arm64.text.bin"
                bin_p.write_bytes(code_bytes)
                diff_c = td_p / "sha512_hashlib_diff.c"
                diff_exe = td_p / "sha512_hashlib_diff"
                diff_c.write_text(r"""
#include <errno.h>
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef void (*sha512_fn)(uint8_t out[64], const uint8_t *msg, uint64_t mn);

static size_t parse_entry_off(const char *s, size_t max_sz) {
    if (!s || !*s) exit(2);
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') exit(2);
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || *end != '\0' || max_sz < 4u || v > (unsigned long long)(max_sz - 4u) || (v & 3ULL) != 0) {
        exit(2);
    }
    return (size_t)v;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    FILE *f = fopen(argv[1], "rb");
    if (!f || fseek(f, 0, SEEK_END) != 0) return 2;
    long sz = ftell(f);
    if (sz < 4 || sz > (1L << 24) || fseek(f, 0, SEEK_SET) != 0) return 2;
    size_t csz = (size_t)sz;
    size_t entry_off = parse_entry_off(argv[2], csz);
    uint8_t *tmp = (uint8_t *)malloc(csz);
    if (!tmp || fread(tmp, 1, csz, f) != csz) { free(tmp); fclose(f); return 2; }
    fclose(f);
    if (!pthread_jit_write_protect_supported_np()) { free(tmp); return 2; }
    long pg = sysconf(_SC_PAGESIZE);
    if (pg <= 0) { free(tmp); return 2; }
    size_t ps = (size_t)pg;
    size_t psz = ((csz + ps - 1u) / ps) * ps;
    void *mem = mmap(NULL, psz, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) { free(tmp); return 2; }
    pthread_jit_write_protect_np(0);
    memcpy(mem, tmp, csz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, psz);
    free(tmp);
    sha512_fn fn = (sha512_fn)((uint8_t *)mem + entry_off);

    FILE *vec = fopen(argv[3], "rb");
    if (!vec) { munmap(mem, psz); return 2; }
    uint32_t n = 0;
    if (fread(&n, 4, 1, vec) != 1) { fclose(vec); munmap(mem, psz); return 2; }
    uint8_t msg[1024], want[64], got[64];
    for (uint32_t i = 0; i < n; i++) {
        uint32_t mlen = 0;
        if (fread(&mlen, 4, 1, vec) != 1 || mlen > 1024) { fclose(vec); munmap(mem, psz); return 2; }
        if (mlen > 0 && fread(msg, 1, mlen, vec) != mlen) { fclose(vec); munmap(mem, psz); return 2; }
        if (fread(want, 1, 64, vec) != 64) { fclose(vec); munmap(mem, psz); return 2; }
        fn(got, msg, (uint64_t)mlen);
        if (memcmp(got, want, 64) != 0) {
            fprintf(stderr, "HASHLIB MISMATCH at i=%u len=%u\n", i, mlen);
            fclose(vec);
            munmap(mem, psz);
            return 1;
        }
    }
    fclose(vec);
    munmap(mem, psz);
    printf("HASHLIB_SHA512_PASS %u/%u\n", n, n);
    return 0;
}
""", encoding="utf-8")
                subprocess.run(["cc", "-O2", "-Wall", "-Wextra", str(diff_c), "-o", str(diff_exe)], check=True)
                r_hl = subprocess.run([str(diff_exe), str(bin_p), str(entry_off), str(vec_p)], capture_output=True, text=True, check=True)
                self.assertIn("HASHLIB_SHA512_PASS 120/120", r_hl.stdout)
                print(r_hl.stdout.strip(), file=sys.stderr)
            else:
                self.skipTest("host platform not Linux x86-64 or macOS arm64")


if __name__ == "__main__":
    unittest.main()
