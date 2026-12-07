#!/usr/bin/env python3
"""End-to-end verification and real-silicon tests for Ode's RFC 8878 Zstandard decompressor.

Verifies the 6-module pure High-Level Ode RFC 8878 decompressor (`proof-core/examples/zstd/`):
  - `zstd_xxh64.ode`      (XXH64 low-32 content checksum)
  - `zstd_bits.ode`       (reverse bitstreams and RFC 8878 FSE/LZ77 tables)
  - `zstd_fse.ode`        (Predefined, RLE, and FSE sequence table decoding)
  - `zstd_huff.ode`       (Direct/FSE weights, canonical Huffman tree, 1- & 4-stream literals)
  - `zstd_seq.ode`        (51-bit 3-table descriptors, interleaved FSE sequences, Repeat_Offset)
  - `zstd_decompress.ode` (skippable frames, FHD, multi-block Raw/RLE/Compressed, Treeless,
                           Repeat_Mode, cross-block LZ77, XXH64 checksum, strict error rejection)

Tests:
  1. Deterministic prefilter work budget in `kcheck/ode.py` (`FuelExhausted`, `each` fuel) and
     `lang/refute_conc.py` (`spec_fuel` / `ODE_PREFILTER_MAX_STEPS` + `_SPEC_CACHE`): bounded
     graceful skip on deep specs, while real bugs are still refuted when fuel suffices.
  2. Dual-ISA (`x86_64` and `arm64`) dual-verifier (`odeverify` + `ode-verify2` = `shown`) proof
     verification with identical 52-char BLAKE3 contract ID, 100% `.text` byte coverage (0 hooks,
     0 undefs, 0 extra exec sections), and 1-byte `.text` tamper rejection by both verifiers.
  3. Real-silicon native execution on Linux x86-64 (`cc -shared` + `ctypes` with guard canaries)
     and macOS Apple Silicon (relocated ELF64 `.text` via strict `MAP_JIT` C runner with guard
     canaries) against 100+ RFC 8878 frames:
       - 80+ real `compression.zstd` / `zstd` frames across levels 1, 3, 12, 19, checksum on/off,
         lengths 0..2048 B (empty, tiny, RLE, incompressible random, English prose, overlapping
         LZ77 offsets 1 and 3, all 256 byte values, structured JSON, skewed binary);
       - skippable frames (multiple leading and trailing, zero and non-zero payloads);
       - multi-block Raw + RLE + Raw, cross-block LZ77 match, multi-block `Repeat_Mode` sequences,
         and multi-block `Treeless` Huffman literals;
       - 14 negative/corrupt frames (empty, short, bad magic, reserved FHD bit, non-zero dict ID,
         bad XXH64 checksum, trailing garbage, >2048 B RLE and compressed payloads, reserved block
         type 3, FCS mismatch, truncated frame, truncated skippable frame, out-of-bounds LZ77)
         confirming exact `0xFFFFFFFFFFFFFFFF` return, 2048 zero output bytes, and intact canaries.
"""
import concurrent.futures
import ctypes
import os
import platform
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ZSTD_DIR = HERE / "examples" / "zstd"
for p in (str(ROOT / "lang"), str(ROOT / "kcheck"), str(HERE)):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode
import ode_audit
import ode_canon
import refute_conc

EXPECTED_MODULES = {
    "zstd_xxh64.ode": "76pxdcpsdwbrxt7nk5wqycsmdpjdkpsmmufhi46bftgyh6d5hxoq",
    "zstd_bits.ode": "fsxysjzmpk4whzgchf7nc5sv42ilrmtxvc6d4ncypfopv5nzsvsa",
    "zstd_fse.ode": "icbwvbwhm5xmrmtluvlkgs7p6c3oi2ia6hghbwd5bolomnlilbiq",
    "zstd_huff.ode": "vr7qajl6mybzqcqxcg5tf4nele2nemcma2hs6kwgqgyntxbdfxha",
    "zstd_seq.ode": "7fblksgimvxjcbsffi4y264svgcr3fywtrn5vp5n2p26pne54o5a",
    "zstd_decompress.ode": "4juymybey5lfiki7d7uuoze7525qektm6vxfviit2f7jkw5i56fq",
}
EXPECTED_CID = "zusxojtw5wss4wx2jz3iyj46rcg2yhdcudcpxqrehnybsw2qruza"
EXPECTED_FN_COUNT = 120
ERR_RET = (1 << 64) - 1

IS_LINUX_X86 = (platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"))
IS_MAC_ARM = (platform.system() == "Darwin" and platform.machine() == "arm64")

try:
    from compression import zstd as _py_zstd
except ImportError:
    _py_zstd = None


def _zstd_compress(data: bytes, level: int = 3, checksum: bool = False) -> bytes:
    if _py_zstd is not None:
        opts = {_py_zstd.CompressionParameter.compression_level: level}
        if checksum:
            opts[_py_zstd.CompressionParameter.checksum_flag] = 1
        return _py_zstd.compress(data, options=opts)
    zbin = shutil.which("zstd")
    if not zbin:
        raise RuntimeError("neither Python compression.zstd nor zstd CLI is available")
    cmd = [zbin, f"-{level}", "-c", "--check" if checksum else "--no-check"]
    r = subprocess.run(cmd, input=data, capture_output=True, check=True)
    return r.stdout


def _zstd_decompress(frame: bytes) -> bytes:
    if _py_zstd is not None:
        return _py_zstd.decompress(frame)
    zbin = shutil.which("zstd")
    if not zbin:
        raise RuntimeError("neither Python compression.zstd nor zstd CLI is available")
    r = subprocess.run([zbin, "-d", "-c"], input=frame, capture_output=True, check=True)
    return r.stdout


def _zstd_hdr(fcs: int, single: bool = True, chk: bool = False) -> bytes:
    fhd = (0x20 if single else 0) | (0x04 if chk else 0)
    if fcs <= 255 and single:
        return struct.pack("<IBB", 0xFD2FB528, fhd, fcs)
    if fcs <= 65791:
        fhd |= 0x40
        return struct.pack("<IBH", 0xFD2FB528, fhd, fcs - 256)
    raise ValueError(fcs)


def _blk_hdr(last: int, btype: int, bsize: int) -> bytes:
    v = (1 if last else 0) | (btype << 1) | (bsize << 3)
    return bytes([v & 255, (v >> 8) & 255, (v >> 16) & 255])


def _source_bundle_digest() -> str:
    parts = []
    for name in sorted(EXPECTED_MODULES):
        raw = (ZSTD_DIR / name).read_bytes()
        parts.append(f"{name}:{ode_canon.blake3_b32(raw)}\n".encode("ascii"))
    return ode_canon.blake3_b32(b"".join(parts))


def _build_or_load_verified(td_p: Path):
    """Build or load content-matched dual-ISA verified artifacts, always auditing both ISAs."""
    cache_env = os.environ.get("ODE_ZSTD_CACHE_DIR", "").strip()
    bundle_b3 = _source_bundle_digest()
    objs = {}
    proofs = {}
    if cache_env:
        cdir = Path(cache_env)
        tag = cdir / "bundle.src.b3"
        if tag.is_file() and tag.read_text().strip() == bundle_b3:
            ok_all = True
            for isa in ("x86_64", "arm64"):
                o_p = cdir / f"zstd_{isa}.o"
                p_p = cdir / f"zstd_{isa}.proof"
                if not (o_p.is_file() and p_p.is_file()):
                    ok_all = False
                    break
                objs[isa] = o_p
                proofs[isa] = p_p
            if ok_all:
                audits = {}
                for isa in ("x86_64", "arm64"):
                    audits[isa] = ode_audit.audit_binary(
                        str(objs[isa]), str(proofs[isa]), verifier="both"
                    )
                return objs, proofs, audits

    src = str(ZSTD_DIR / "zstd_decompress.ode")
    stores = [str(ZSTD_DIR)]

    def pack_one(isa: str):
        o_p = td_p / f"zstd_{isa}.o"
        p_p = td_p / f"zstd_{isa}.proof"
        res = ode_audit.pack_verified(
            src,
            out_obj=str(o_p),
            out_proof=str(p_p),
            fn_name="zstd_decompress",
            target=isa,
            c_abi=True,
            verifier="both",
            stores=stores,
        )
        return isa, o_p, p_p, res

    audits = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        futs = [pool.submit(pack_one, isa) for isa in ("x86_64", "arm64")]
        for fut in concurrent.futures.as_completed(futs):
            isa, o_p, p_p, res = fut.result()
            objs[isa] = o_p
            proofs[isa] = p_p
            audits[isa] = res

    if cache_env:
        cdir = Path(cache_env)
        cdir.mkdir(parents=True, exist_ok=True)
        for isa in ("x86_64", "arm64"):
            shutil.copy2(objs[isa], cdir / f"zstd_{isa}.o")
            shutil.copy2(proofs[isa], cdir / f"zstd_{isa}.proof")
        (cdir / "bundle.src.b3").write_text(bundle_b3 + "\n")
    return objs, proofs, audits


def _build_rfc8878_vectors():
    """Build deterministic real + multi-block + adversarial RFC 8878 test vectors."""
    rng = random.Random(20261207)
    payloads = [
        ("empty", b""),
        ("1B", b"A"),
        ("7B", b"Hello!."),
        ("31B", b"The quick brown fox jumps over "),
        ("32B", b"The quick brown fox jumps over t"),
        ("64B_rep", b"abcd" * 16),
        ("rle_500", b"Z" * 500),
        ("rle_2048", b"\x5a" * 2048),
        ("raw_512", bytes(rng.randrange(256) for _ in range(512))),
        ("raw_2048", bytes(rng.randrange(256) for _ in range(2048))),
        ("english_200", (b"Simple code with verified machine instructions beats hidden compiler tricks. " * 4)[:200]),
        ("english_1024", (b"In Zstandard (RFC 8878), literals can be raw, RLE, Huffman-coded, or treeless, while sequences use predefined, RLE, FSE, or repeat tables! " * 10)[:1024]),
        ("english_2048", (b"Ode proves machine code instructions directly against readable specs without relying on the compiler or prover. Verification is small, fast, and deterministic. " * 16)[:2048]),
        ("overlap_off1", b"X" + b"Y" * 100 + b"Z" * 900),
        ("overlap_off3", b"ABC" * 600 + b"DEF" * 80),
        ("all_256_x8", bytes(range(256)) * 8),
        ("json_1800", (b'{"id":12345,"name":"ode-zstd","ok":true,"tags":["rfc8878","x86_64","arm64"],"score":99.5},\n' * 22)[:1800]),
        ("binary_skew_1777", bytes([0] * 400 + [1, 2, 3] * 200 + [255] * 300 + [42, 43, 44, 45] * 100 + list(range(77)))),
    ]

    pos = []
    for name, data in payloads:
        for lvl in (1, 3, 12, 19):
            for chk in (False, True):
                frame = _zstd_compress(data, level=lvl, checksum=chk)
                assert _zstd_decompress(frame) == data
                pos.append((f"{name}_l{lvl}_c{int(chk)}", frame, data))

    # Multiple leading and trailing skippable frames
    skip1 = struct.pack("<II", 0x184D2A50, 5) + b"hello"
    skip2 = struct.pack("<II", 0x184D2A5F, 0)
    skip3 = struct.pack("<II", 0x184D2A57, 12) + b"0123456789ab"
    d_skip = b"Skippable frame test payload! " * 30
    f_skip = skip1 + skip2 + _zstd_compress(d_skip, level=12, checksum=True) + skip3 + skip2
    assert _zstd_decompress(f_skip) == d_skip
    pos.append(("skippable_multi", f_skip, d_skip))

    # Multi-block 1: Raw + RLE + Raw
    p1 = b"FirstBlock!" + b"Q" * 70 + b"ThirdBlock!"
    f_mb1 = (
        _zstd_hdr(len(p1))
        + _blk_hdr(0, 0, 11) + b"FirstBlock!"
        + _blk_hdr(0, 1, 70) + b"Q"
        + _blk_hdr(1, 0, 11) + b"ThirdBlock!"
    )
    assert _zstd_decompress(f_mb1) == p1
    pos.append(("mb1_raw_rle_raw", f_mb1, p1))

    # Multi-block 2: Raw 200 B + Compressed cross-block LZ77 (off=150, ml=40)
    b1 = bytes((i * 13 + 7) & 255 for i in range(200))
    lits2 = bytes([(5 << 3) | 0]) + b"HELLO"
    seqs2 = bytes([1, (1 << 6) | (1 << 4) | (1 << 2), 5, 7, 34, 0x33, 0x01])
    blk2 = lits2 + seqs2
    p2 = b1 + b"HELLO" + b1[205 - 150 : 205 - 150 + 40]
    f_mb2 = _zstd_hdr(len(p2)) + _blk_hdr(0, 0, len(b1)) + b1 + _blk_hdr(1, 2, len(blk2)) + blk2
    assert _zstd_decompress(f_mb2) == p2
    pos.append(("mb2_crossblk_lz77", f_mb2, p2))

    # Multi-block 3: Repeat_Mode (block 1 sets RLE seq tables, block 2 uses Repeat_Mode 3,3,3)
    lits3a = bytes([(4 << 3) | 0]) + b"ABCD"
    seqs3a = bytes([1, (1 << 6) | (1 << 4) | (1 << 2), 4, 2, 1, 0x07])
    blk3a = lits3a + seqs3a
    lits3b = bytes([(4 << 3) | 0]) + b"WXYZ"
    seqs3b = bytes([1, (3 << 6) | (3 << 4) | (3 << 2), 0x07])
    blk3b = lits3b + seqs3b
    p3 = b"ABCDABCDWXYZWXYZ"
    f_mb3 = _zstd_hdr(len(p3)) + _blk_hdr(0, 2, len(blk3a)) + blk3a + _blk_hdr(1, 2, len(blk3b)) + blk3b
    assert _zstd_decompress(f_mb3) == p3
    pos.append(("mb3_repeat_mode", f_mb3, p3))

    # Multi-block 4: Treeless Huffman literals (block 1 builds real Huffman tree, block 2 reuses it)
    rng_h = random.Random(42)
    s_huff = bytes(rng_h.choices(b"eeeeeetttaaaooiiinnssrhldcum", k=120))
    f_h1 = _zstd_compress(s_huff, level=1)
    fhd1 = f_h1[4]
    hdr_len1 = (
        4 + 1 + (0 if (fhd1 & 0x20) else 1)
        + (1 if ((fhd1 >> 6) == 0 and (fhd1 & 0x20)) else (2 if (fhd1 >> 6) == 1 else 0))
    )
    bh1 = f_h1[hdr_len1] | (f_h1[hdr_len1 + 1] << 8) | (f_h1[hdr_len1 + 2] << 16)
    bsz1 = bh1 >> 3
    blk1_body = f_h1[hdr_len1 + 3 : hdr_len1 + 3 + bsz1]
    assert (blk1_body[0] & 3) == 2
    sf = (blk1_body[0] >> 2) & 3
    h3 = blk1_body[0] | (blk1_body[1] << 8) | (blk1_body[2] << 16)
    reg_sz = (h3 >> 4) & 0x3FF
    cmp_sz = (h3 >> 14) & 0x3FF
    tree_hdr_byte = blk1_body[3]
    tree_sz = (tree_hdr_byte + 1) if tree_hdr_byte < 128 else (((tree_hdr_byte - 127) + 1) // 2 + 1)
    huff_stream = blk1_body[3 + tree_sz : 3 + cmp_sz]
    t_hdr = 3 | (sf << 2) | (reg_sz << 4) | (len(huff_stream) << 14)
    blk_treeless = bytes([t_hdr & 255, (t_hdr >> 8) & 255, (t_hdr >> 16) & 255]) + huff_stream + b"\x00"
    exp_b1 = _zstd_decompress(_zstd_hdr(len(s_huff)) + _blk_hdr(1, 2, len(blk1_body)) + blk1_body)
    f_mb4 = (
        _zstd_hdr(len(exp_b1) + reg_sz)
        + _blk_hdr(0, 2, len(blk1_body)) + blk1_body
        + _blk_hdr(1, 2, len(blk_treeless)) + blk_treeless
    )
    exp_mb4 = _zstd_decompress(f_mb4)
    pos.append(("mb4_treeless_huff", f_mb4, exp_mb4))

    # 14 Negative / corrupt frames
    good = _zstd_compress(b"Verify me strictly! " * 20, level=6, checksum=True)
    negs = [
        ("empty_in", b""),
        ("short_3B", b"\x28\xb5\x2f"),
        ("bad_magic", b"\x00\x00\x00\x00" + good[4:]),
        ("bad_resv_bit", good[:4] + bytes([good[4] | 0x08]) + good[5:]),
        ("nonzero_dict_id", good[:4] + bytes([good[4] | 0x01]) + good[5:]),
        ("bad_checksum", good[:-1] + bytes([good[-1] ^ 0x01])),
        ("trailing_garbage", good + b"\x99"),
        ("too_big_2049_rle", _zstd_compress(b"A" * 2049, level=3)),
        ("too_big_2049_cmp", _zstd_compress(b"abcd1234" * 260, level=12)),
        ("resv_block_type3", _zstd_hdr(10) + _blk_hdr(1, 3, 5) + b"12345"),
        ("fcs_mismatch", _zstd_hdr(10) + _blk_hdr(1, 0, 5) + b"12345"),
        ("truncated_frame", good[:-3]),
        ("bad_skippable_trunc", struct.pack("<II", 0x184D2A50, 20) + b"short"),
        ("bad_lz77_oob_off", _zstd_hdr(8) + _blk_hdr(1, 2, 8) + bytes([(4 << 3) | 0]) + b"ABCD" + bytes([1, (1 << 6) | (1 << 4) | (1 << 2), 4, 5, 1, 0xFF])),
    ]
    return pos, negs


_ARM64_JIT_HARNESS_C = r"""
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint64_t (*zstd_fn_t)(uint8_t *out, const uint8_t *src, uint64_t sn);

static uint32_t rd_u32(FILE *f) {
    uint8_t b[4];
    if (fread(b, 1, 4, f) != 4) exit(11);
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: runner code.bin entry_off vectors.bin\n"); return 2; }
    FILE *fc = fopen(argv[1], "rb");
    if (!fc) { perror("fopen code"); return 2; }
    fseek(fc, 0, SEEK_END);
    long csz_l = ftell(fc);
    if (csz_l < 4 || csz_l > (1L << 24) || fseek(fc, 0, SEEK_SET) != 0) return 2;
    size_t csz = (size_t)csz_l;
    size_t entry_off = (size_t)strtoull(argv[2], NULL, 10);
    if ((entry_off & 3u) || entry_off >= csz) return 2;
    uint8_t *tmp = (uint8_t *)malloc(csz);
    if (!tmp || fread(tmp, 1, csz, fc) != csz) return 2;
    fclose(fc);

    long pg = sysconf(_SC_PAGESIZE);
    if (pg <= 0 || !pthread_jit_write_protect_supported_np()) return 2;
    size_t ps = (size_t)pg;
    size_t psz = ((csz + ps - 1u) / ps) * ps;
    void *m = mmap(NULL, psz, PROT_READ | PROT_WRITE | PROT_EXEC,
                   MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); return 3; }
    pthread_jit_write_protect_np(0);
    memcpy(m, tmp, csz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(m, csz);
    free(tmp);

    zstd_fn_t fn = (zstd_fn_t)((uint8_t *)m + entry_off);

    FILE *fv = fopen(argv[3], "rb");
    if (!fv) { perror("fopen vectors"); return 4; }
    uint32_t n_cases = rd_u32(fv);
    const size_t GUARD = 64;
    uint8_t out_buf[64 + 2048 + 64];
    uint8_t zero_2048[2048];
    memset(zero_2048, 0, sizeof(zero_2048));
    uint8_t guard_pat[64];
    memset(guard_pat, 0xA5, sizeof(guard_pat));

    for (uint32_t ci = 0; ci < n_cases; ci++) {
        uint32_t is_err = rd_u32(fv);
        uint32_t flen = rd_u32(fv);
        uint32_t elen = rd_u32(fv);
        if (flen > 65535 || elen > 2048) return 12;
        uint8_t *src_wrap = (uint8_t *)malloc(GUARD + flen + GUARD + 1);
        uint8_t *src_copy = (uint8_t *)malloc(flen + 1);
        uint8_t *exp_buf = (uint8_t *)malloc(elen + 1);
        if (!src_wrap || !src_copy || !exp_buf) return 13;
        memset(src_wrap, 0x5A, GUARD + flen + GUARD);
        if (flen > 0 && fread(src_wrap + GUARD, 1, flen, fv) != flen) return 14;
        if (flen > 0) memcpy(src_copy, src_wrap + GUARD, flen);
        if (elen > 0 && fread(exp_buf, 1, elen, fv) != elen) return 15;

        memset(out_buf, 0xA5, GUARD);
        memset(out_buf + GUARD, 0xCC, 2048);
        memset(out_buf + GUARD + 2048, 0xA5, GUARD);

        uint64_t got = fn(out_buf + GUARD, src_wrap + GUARD, (uint64_t)flen);

        if (memcmp(out_buf, guard_pat, GUARD) != 0 ||
            memcmp(out_buf + GUARD + 2048, guard_pat, GUARD) != 0) {
            fprintf(stderr, "case %u: output guard canary corrupted\n", ci);
            return 20;
        }
        if (flen > 0 && memcmp(src_wrap + GUARD, src_copy, flen) != 0) {
            fprintf(stderr, "case %u: input buffer modified\n", ci);
            return 21;
        }
        if (is_err) {
            if (got != UINT64_MAX) {
                fprintf(stderr, "case %u: expected ERR, got %llu\n", ci, (unsigned long long)got);
                return 22;
            }
            if (memcmp(out_buf + GUARD, zero_2048, 2048) != 0) {
                fprintf(stderr, "case %u: error output not zeroed\n", ci);
                return 23;
            }
        } else {
            if (got != (uint64_t)elen) {
                fprintf(stderr, "case %u: ret=%llu want=%u\n", ci, (unsigned long long)got, elen);
                return 24;
            }
            if (elen > 0 && memcmp(out_buf + GUARD, exp_buf, elen) != 0) {
                fprintf(stderr, "case %u: payload byte mismatch\n", ci);
                return 25;
            }
            if (elen < 2048 && memcmp(out_buf + GUARD + elen, zero_2048, 2048 - elen) != 0) {
                fprintf(stderr, "case %u: non-zero tail bytes\n", ci);
                return 26;
            }
        }
        free(src_wrap);
        free(src_copy);
        free(exp_buf);
    }
    fclose(fv);
    munmap(m, psz);
    printf("ARM64_ZSTD_NATIVE_PASS %u/%u\n", n_cases, n_cases);
    return 0;
}
"""


class TestZstdDecompress(unittest.TestCase):
    def test_01_deterministic_prefilter_budget(self):
        """`kcheck/ode.py` and `lang/refute_conc.py` bound concrete spec evaluation deterministically."""
        # 1. `each` comprehension without inner `def` calls still respects `spec.fuel` via `ode.FuelExhausted`.
        spec_each = ode.Spec(
            "def big(n) { [i + 1 for i in 0..n] }\n"
        )
        N = ode.Numbers()
        spec_each.fuel = 50
        with self.assertRaises(ode.FuelExhausted):
            spec_each.call(N, "big", 1000)

        # 2. `refute_function` skips cleanly when `spec_fuel` is tight, yet catches real bugs when sufficient.
        src_ode = (
            "def heavy(k) { if k == 0 then 0 else 1 + heavy(k - 1) }\n"
            "fn bad_heavy(k: number) -> u64\n"
            "    requires k >= 50, k <= 200\n"
            "    returns heavy(k)\n"
            "    trace depends on k\n"
            "{\n"
            "    return k + 1\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory(prefix="ode_zstd_pf_") as td:
            p = Path(td) / "heavy.ode"
            p.write_text(src_ode)
            import estimate
            import ode_tool
            import ode_unified
            _, compiled = ode_tool.compile_source(str(p), target="x86_64")
            parsed = ode_unified.parse_unified(src_ode, str(p))
            spec_txt, _ = ode_unified.extract_spec(parsed, target_key="x86_64", fn_name="bad_heavy", src=str(p))
            out_o = Path(td) / "heavy.o"
            out_o.write_bytes(compiled[0]["elf"])
            sym_h = compiled[0]["symbol"]
            _, dec = estimate.decode_object(str(out_o), sym_h, "x86_64")
            progs = {sym_h: dec}

            # Tight deterministic budget -> clean skip, never hangs.
            r_skip = refute_conc.refute_function(
                progs, sym_h, spec_txt, "x86_64", cases=4, spec_fuel=10
            )
            self.assertEqual(r_skip["status"], "skipped", r_skip)

            # Ample budget -> catches the off-by-one bug (`k + 1` vs `k`).
            r_bad = refute_conc.refute_function(
                progs, sym_h, spec_txt, "x86_64", cases=4, spec_fuel=50000
            )
            self.assertEqual(r_bad["status"], "FALSE", r_bad)

    def test_02_module_digests_dual_isa_dual_verifier_and_native(self):
        """Dual-ISA dual-verifier proof check, tamper rejection, and real-silicon RFC 8878 execution."""
        for fname, want_b3 in EXPECTED_MODULES.items():
            got_b3 = ode_canon.blake3_b32((ZSTD_DIR / fname).read_bytes())
            self.assertEqual(got_b3, want_b3, f"module digest mismatch for {fname}")

        with tempfile.TemporaryDirectory(prefix="ode_zstd_test_") as td:
            td_p = Path(td)
            objs, proofs, audits = _build_or_load_verified(td_p)

            for isa in ("x86_64", "arm64"):
                res = audits[isa]
                self.assertEqual(res["verdict"], "shown", f"{isa}: {res}")
                self.assertEqual(res.get("contract_b32"), EXPECTED_CID, isa)
                vs = res.get("verifiers") or {}
                self.assertTrue(vs.get("odeverify", {}).get("ok"), f"{isa} odeverify: {vs}")
                self.assertTrue(vs.get("verify2", {}).get("ok"), f"{isa} verify2: {vs}")
                cov = res.get("coverage") or {}
                self.assertEqual(cov.get("functions"), EXPECTED_FN_COUNT, f"{isa}: {cov}")
                self.assertEqual(cov.get("code_bytes"), cov.get("text_bytes"), f"{isa}: {cov}")
                self.assertEqual(cov.get("exported_symbols"), 1, f"{isa}: {cov}")
                self.assertEqual(cov.get("extra_exec_sections"), 0, f"{isa}: {cov}")
                self.assertEqual(cov.get("hooks"), 0, f"{isa}: {cov}")
                self.assertEqual(cov.get("undef_symbols"), 0, f"{isa}: {cov}")

                # 1-byte `.text` tamper must be rejected by BOTH independent verifiers.
                elf_bytes = bytearray(objs[isa].read_bytes())
                parsed = ode_audit.parse_elf64(bytes(elf_bytes))
                txt_sec = next(s for s in parsed["sections"] if s["name"] == ".text")
                tamper_off = txt_sec["offset"] + 4
                elf_bytes[tamper_off] ^= 0x01
                tampered_o = td_p / f"tampered_{isa}.o"
                tampered_o.write_bytes(bytes(elf_bytes))
                for vname in ("odeverify", "verify2"):
                    r_bad = ode_audit.audit_binary(str(tampered_o), str(proofs[isa]), verifier=vname)
                    self.assertNotEqual(
                        r_bad["verdict"], "shown", f"{isa}/{vname} accepted tampered .text!"
                    )

            pos, negs = _build_rfc8878_vectors()
            sym = f"ode_{EXPECTED_CID}"

            if IS_LINUX_X86:
                so_path = td_p / "libzstd_ode.so"
                subprocess.run(
                    ["cc", "-shared", "-o", str(so_path), str(objs["x86_64"])], check=True
                )
                lib = ctypes.CDLL(str(so_path))
                fn = getattr(lib, sym)
                fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
                fn.restype = ctypes.c_uint64

                guard = b"\xA5" * 64
                for name, frame, expected in pos:
                    out_wrap = ctypes.create_string_buffer(guard + (b"\xCC" * 2048) + guard, 64 + 2048 + 64)
                    src_wrap = ctypes.create_string_buffer(guard + frame + guard, 64 + len(frame) + 64)
                    ret = fn(ctypes.addressof(out_wrap) + 64, ctypes.addressof(src_wrap) + 64, len(frame))
                    raw_out = out_wrap.raw
                    self.assertEqual(raw_out[:64], guard, f"{name}: leading output canary corrupted")
                    self.assertEqual(raw_out[64 + 2048 :], guard, f"{name}: trailing output canary corrupted")
                    self.assertEqual(src_wrap.raw[64 : 64 + len(frame)], frame, f"{name}: src modified")
                    self.assertEqual(ret, len(expected), f"{name}: ret={ret:#x} want={len(expected)}")
                    self.assertEqual(raw_out[64 : 64 + len(expected)], expected, f"{name}: payload mismatch")
                    self.assertEqual(
                        raw_out[64 + len(expected) : 64 + 2048],
                        b"\x00" * (2048 - len(expected)),
                        f"{name}: non-zero tail",
                    )

                for name, frame in negs:
                    out_wrap = ctypes.create_string_buffer(guard + (b"\xCC" * 2048) + guard, 64 + 2048 + 64)
                    src_wrap = ctypes.create_string_buffer(guard + frame + guard, 64 + len(frame) + 64)
                    ret = fn(ctypes.addressof(out_wrap) + 64, ctypes.addressof(src_wrap) + 64, len(frame))
                    raw_out = out_wrap.raw
                    self.assertEqual(raw_out[:64], guard, f"{name}: leading output canary corrupted")
                    self.assertEqual(raw_out[64 + 2048 :], guard, f"{name}: trailing output canary corrupted")
                    self.assertEqual(ret, ERR_RET, f"{name}: expected ERR, got {ret}")
                    self.assertEqual(raw_out[64 : 64 + 2048], b"\x00" * 2048, f"{name}: error output not zeroed")

                print(f"X86_64_ZSTD_NATIVE_PASS {len(pos) + len(negs)}/{len(pos) + len(negs)}", file=sys.stderr)

            elif IS_MAC_ARM:
                from test_mlkem_ring import _extract_relocated_arm64_text
                code_bytes, entry_off = _extract_relocated_arm64_text(objs["arm64"], sym)
                code_bin = td_p / "zstd_arm64.text.bin"
                code_bin.write_bytes(code_bytes)

                vec_chunks = [struct.pack("<I", len(pos) + len(negs))]
                for _, frame, expected in pos:
                    vec_chunks.append(struct.pack("<III", 0, len(frame), len(expected)))
                    vec_chunks.append(frame)
                    vec_chunks.append(expected)
                for _, frame in negs:
                    vec_chunks.append(struct.pack("<III", 1, len(frame), 0))
                    vec_chunks.append(frame)
                vec_bin = td_p / "zstd_vectors.bin"
                vec_bin.write_bytes(b"".join(vec_chunks))

                c_src = td_p / "zstd_arm64_runner.c"
                c_src.write_text(_ARM64_JIT_HARNESS_C)
                exe = td_p / "zstd_arm64_runner"
                subprocess.run(["cc", "-O2", "-Wall", "-Wextra", str(c_src), "-o", str(exe)], check=True)
                r = subprocess.run([str(exe), str(code_bin), str(entry_off), str(vec_bin)], capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, f"arm64 native failed: {r.stderr}\n{r.stdout}")
                total = len(pos) + len(negs)
                self.assertIn(f"ARM64_ZSTD_NATIVE_PASS {total}/{total}", r.stdout)
                print(r.stdout.strip(), file=sys.stderr)


if __name__ == "__main__":
    unittest.main()
