#!/usr/bin/env python3
"""Official LZ4 block decompressor verified on x86-64 and AArch64.

    python3 examples/lz4/test_lz4.py

Packs and verifies `lz4_decompress` on both targets with both verifiers
(`accord-verify-lean` and `accord-verify-rust`), checks that single-byte machine-code
tampering and CVE-style source mutations (dropping zero-offset or bounds
checks) are refused, and on Linux links the verified object and runs it
against structured LZ4 blocks (overlapping RLE, repeating motifs, extended
literal/match lengths, 256-byte boundaries), 100 randomized LZ4 compressor
roundtrips, and 200 randomized malformed/truncated adversarial streams
compared with a reference Python LZ4 block decoder.
"""
import ctypes
from pathlib import Path
import platform
import random
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for d in (ROOT / "lang", ROOT / "proof-core"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import ode_audit

SOURCE = HERE / "lz4_block.ode"
CONTRACT_ID = "5j52aqmmgzpe7tiigq2jp2gewhq4wzkbgyk4rb7ifmnb2hwd3xiq"


def _text_offset(elf_bytes):
    e_shoff = struct.unpack_from("<Q", elf_bytes, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", elf_bytes, 58)
    str_off = struct.unpack_from("<Q", elf_bytes, e_shoff + e_shstrndx * e_shentsize + 24)[0]
    for i in range(e_shnum):
        hdr = e_shoff + i * e_shentsize
        sh_name = struct.unpack_from("<I", elf_bytes, hdr)[0]
        end = elf_bytes.index(b"\x00", str_off + sh_name)
        if elf_bytes[str_off + sh_name : end] == b".text":
            sh_offset, sh_size = struct.unpack_from("<QQ", elf_bytes, hdr + 24)
            return sh_offset + sh_size // 2
    raise AssertionError("no .text section found")


def _lz4_seq(lits, off=None, mlen=None):
    out = bytearray()
    ll = len(lits)
    ml = 0 if mlen is None else mlen - 4
    tok = (min(ll, 15) << 4) | (0 if mlen is None else min(ml, 15))
    out.append(tok)
    if ll >= 15:
        rem = ll - 15
        while rem >= 255:
            out.append(255)
            rem -= 255
        out.append(rem)
    out.extend(lits)
    if mlen is not None:
        out.extend(struct.pack("<H", off))
        if ml >= 15:
            rem = ml - 15
            while rem >= 255:
                out.append(255)
                rem -= 255
            out.append(rem)
    return bytes(out)


def _lz4_compress_ref(raw):
    """Minimal spec-compliant LZ4 block compressor (including overlapping matches)."""
    if not raw:
        return b""
    out = bytearray()
    n = len(raw)
    anchor = 0
    pos = 0
    # Leave at least 5 literal bytes at the end per LZ4 block format convention.
    while pos + 9 <= n:
        best_len = 0
        best_off = 0
        for off in range(1, min(pos, 65535) + 1):
            m = 0
            while pos + m < n - 5 and raw[pos + m] == raw[pos + m - off]:
                m += 1
            if m >= 4 and m > best_len:
                best_len = m
                best_off = off
        if best_len >= 4:
            out.extend(_lz4_seq(raw[anchor:pos], best_off, best_len))
            pos += best_len
            anchor = pos
        else:
            pos += 1
    out.extend(_lz4_seq(raw[anchor:n]))
    return bytes(out)


def _lz4_decompress_ref(src, cap=256):
    """Reference LZ4 block decoder returning `(len_or_257, decoded_bytes_or_None)`."""
    if not src:
        return 0, b""
    ip = 0
    n = len(src)
    dst = bytearray()
    while ip < n:
        tok = src[ip]
        ip += 1
        lit = tok >> 4
        if lit == 15:
            if len(dst) + 15 > cap:
                return 257, None
            rem_cap = cap - len(dst) - 15
            if ip >= n:
                return 257, None
            b0 = src[ip]
            ip += 1
            if b0 > rem_cap:
                return 257, None
            if b0 == 255:
                if ip >= n:
                    return 257, None
                b1 = src[ip]
                ip += 1
                if b1 > rem_cap - 255:
                    return 257, None
                lit += 255 + b1
            else:
                lit += b0
        if lit > cap - len(dst) or ip + lit > n:
            return 257, None
        dst.extend(src[ip : ip + lit])
        ip += lit
        if ip == n:
            return len(dst), bytes(dst)
        if ip + 2 > n:
            return 257, None
        off = src[ip] | (src[ip + 1] << 8)
        ip += 2
        if off == 0 or off > len(dst):
            return 257, None
        mlen = (tok & 15) + 4
        if mlen == 19:
            if len(dst) + 19 > cap:
                return 257, None
            rem_cap = cap - len(dst) - 19
            if ip >= n:
                return 257, None
            b0 = src[ip]
            ip += 1
            if b0 > rem_cap:
                return 257, None
            if b0 == 255:
                if ip >= n:
                    return 257, None
                b1 = src[ip]
                ip += 1
                if b1 > rem_cap - 255:
                    return 257, None
                mlen += 255 + b1
            else:
                mlen += b0
        if mlen > cap - len(dst) or ip >= n:
            return 257, None
        for _ in range(mlen):
            dst.append(dst[-off])
    return len(dst), bytes(dst)


class Lz4BlockTests(unittest.TestCase):
    def test_verified_both_targets_and_native_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"lz4_{arch}_") as d:
                obj = Path(d) / "lz4.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="lz4_decompress", target=arch, verifier="both"
                )
                self.assertEqual(res["verdict"], "shown", res)
                self.assertEqual(res["contract_b32"], CONTRACT_ID)
                self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

                # Single-byte code tampering must be refused by both verifiers.
                raw = bytearray(obj.read_bytes())
                raw[_text_offset(raw)] ^= 0x01
                bad_audit = ode_audit.audit(bytes(raw), CONTRACT_ID, verifier="both")
                self.assertFalse(ode_audit.holds(bad_audit), bad_audit)

                if arch == native_arch:
                    so = Path(d) / "lz4.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(obj)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{CONTRACT_ID}")
                    fn.argtypes = [
                        ctypes.POINTER(ctypes.c_uint8),
                        ctypes.POINTER(ctypes.c_uint8),
                        ctypes.c_uint64,
                    ]
                    fn.restype = ctypes.c_uint64

                    def dec(src):
                        dst = (ctypes.c_uint8 * 256)()
                        buf = (ctypes.c_uint8 * max(1, len(src)))(*src)
                        n = fn(dst, buf, len(src))
                        return n, bytes(dst)[:n] if n <= 256 else None

                    # Hand-crafted official edge cases.
                    self.assertEqual(dec(b""), (0, b""))
                    self.assertEqual(dec(_lz4_seq(b"hello world")), (11, b"hello world"))
                    self.assertEqual(dec(_lz4_seq(bytes(range(20)))), (20, bytes(range(20))))
                    s256 = bytes(i & 255 for i in range(256))
                    self.assertEqual(dec(_lz4_seq(s256)), (256, s256))
                    # Overlapping RLE & repeating motifs.
                    self.assertEqual(
                        dec(_lz4_seq(b"A", off=1, mlen=20) + _lz4_seq(b"!")),
                        (22, b"A" * 21 + b"!"),
                    )
                    self.assertEqual(
                        dec(_lz4_seq(b"abc", off=3, mlen=30) + _lz4_seq(b"XYZ")),
                        (36, b"abc" * 11 + b"XYZ"),
                    )
                    self.assertEqual(
                        dec(_lz4_seq(b"Ode!", off=4, mlen=248) + _lz4_seq(b"END!")),
                        (256, b"Ode!" * 63 + b"END!"),
                    )
                    # Adversarial malformed / truncated / CVE-style streams -> exact 257.
                    for bad_in in (
                        b"\x10",
                        b"\xF0",
                        b"\xF0\xFF",
                        b"\x10A\x00",
                        b"\x10A\x00\x00\x00",
                        b"\x10A\x02\x00\x00",
                        _lz4_seq(b"A", off=1, mlen=4),
                        _lz4_seq(b"A" * 256, off=1, mlen=4) + _lz4_seq(b""),
                        _lz4_seq(b"A" * 257),
                    ):
                        self.assertEqual(dec(bad_in)[0], 257, bad_in)

                    # 100 randomized valid LZ4 compressor roundtrips.
                    rng = random.Random(20261229)
                    for i in range(100):
                        mode = i % 4
                        length = rng.randint(0, 256)
                        if mode == 0:
                            plain = rng.randbytes(length)
                        elif mode == 1:
                            alphabet = rng.randbytes(rng.randint(1, 5))
                            plain = bytes(rng.choice(alphabet) for _ in range(length))
                        elif mode == 2:
                            motif = rng.randbytes(rng.randint(1, 8))
                            plain = (motif * ((length // len(motif)) + 1))[:length]
                        else:
                            chunks = [rng.randbytes(rng.randint(1, 12)) for _ in range(4)]
                            plain = b"".join(rng.choice(chunks) for _ in range(30))[:length]
                        comp = _lz4_compress_ref(plain)
                        self.assertEqual(dec(comp), (len(plain), plain))

                    # 200 randomized corrupted / fuzzed streams vs reference decoder.
                    for _ in range(200):
                        fuzzed = rng.randbytes(rng.randint(1, 80))
                        self.assertEqual(dec(fuzzed), _lz4_decompress_ref(fuzzed))

    def test_tampered_cve_variants_are_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("drop_zero_offset_guard", "if off == 0 || off > op1 {", "if off > op1 {"),
            ("overflow_match_guard", "if mlen > 256 - op1 || ip5 >= src.len {", "if ip5 >= src.len {"),
            ("wrong_backref_copy", "buf[op + k] := buf[op + k - off]", "buf[op + k] := buf[op + k - 1]"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"lz4_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="lz4_decompress", target="x86_64", verifier="both",
                    )


if __name__ == "__main__":
    unittest.main()
