#!/usr/bin/env python3
"""RFC 7693 BLAKE2b block compression verified on x86-64 and AArch64.

    python3 examples/blake2b/test_blake2b.py

Packs and verifies `blake2b_compress` on both targets with both verifiers
(`accord-verify-lean` and `accord-verify-rust`), checks that tampered binaries and sources
are refused, and on Linux links the verified object and runs it against
RFC 7693 test vectors (512-bit, 256-bit, and keyed) plus randomized
multi-block inputs compared with `hashlib.blake2b`.
"""
import ctypes
import hashlib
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

SOURCE = HERE / "blake2b.ode"
CONTRACT_ID = "y4xs7kmjcxlj5adwue5hw7nbjztzuc476xchwjrp2ptwatjcva2a"

BLAKE2B_IV = (
    0x6A09E667F3BCC908, 0xBB67AE8584CAA73B,
    0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
    0x510E527FADE682D1, 0x9B05688C2B3E6C1F,
    0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179,
)
MASK64 = (1 << 64) - 1

# RFC 7693 Appendix A / standard BLAKE2b-512 test vectors.
RFC7693_VECTORS = (
    (
        b"",
        "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419"
        "d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce",
    ),
    (
        b"abc",
        "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1"
        "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923",
    ),
    (
        b"The quick brown fox jumps over the lazy dog",
        "a8add4bdddfd93e4877d2746e62817b116364a1fa7bc148d95090bc7333b3673f"
        "82401cf7aa2e4cb1ecd90296e3f14cb5413f8ed77be73045b13914cdcd6a918",
    ),
    (
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu" * 2,
        hashlib.blake2b(
            (
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
                b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            )
            * 2
        ).hexdigest(),
    ),
)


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


def _run_blake2b(fn, msg, *, digest_size=64, key=b""):
    h = list(BLAKE2B_IV)
    h[0] ^= 0x01010000 ^ (len(key) << 8) ^ digest_size
    state = (ctypes.c_uint64 * 8)(*h)
    out = (ctypes.c_uint64 * 8)()
    stream = (key.ljust(128, b"\x00") if key else b"") + msg
    blocks = [stream[i : i + 128] for i in range(0, len(stream), 128)] if stream else [b""]
    total = 0
    for idx, blk in enumerate(blocks):
        total += len(blk)
        padded = blk.ljust(128, b"\x00")
        last = MASK64 if idx == len(blocks) - 1 else 0
        fn(out, state, (ctypes.c_uint8 * 128)(*padded), total & MASK64, total >> 64, last)
        for j in range(8):
            state[j] = out[j]
    return struct.pack("<8Q", *state)[:digest_size].hex()


class Blake2bTests(unittest.TestCase):
    def test_verified_both_targets_and_rfc7693_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"blake2b_{arch}_") as d:
                obj = Path(d) / "blake2b.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="blake2b_compress", target=arch, verifier="both"
                )
                self.assertEqual(res["verdict"], "shown", res)
                self.assertEqual(res["contract_b32"], CONTRACT_ID)
                self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

                # Tampering with a single byte of machine code must be refused by both verifiers.
                raw = bytearray(obj.read_bytes())
                raw[_text_offset(raw)] ^= 0x01
                bad_audit = ode_audit.audit(bytes(raw), CONTRACT_ID, verifier="both")
                self.assertFalse(ode_audit.holds(bad_audit), bad_audit)

                if arch == native_arch:
                    so = Path(d) / "blake2b.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(obj)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{CONTRACT_ID}")
                    fn.argtypes = [
                        ctypes.POINTER(ctypes.c_uint64),
                        ctypes.POINTER(ctypes.c_uint64),
                        ctypes.POINTER(ctypes.c_uint8),
                        ctypes.c_uint64,
                        ctypes.c_uint64,
                        ctypes.c_uint64,
                    ]
                    fn.restype = None

                    for msg, expected in RFC7693_VECTORS:
                        self.assertEqual(_run_blake2b(fn, msg), expected)

                    rng = random.Random(20261229)
                    for length in (1, 17, 63, 127, 128, 129, 255, 256, 257, 512, 1000):
                        msg = rng.randbytes(length)
                        self.assertEqual(_run_blake2b(fn, msg), hashlib.blake2b(msg).hexdigest())
                        self.assertEqual(
                            _run_blake2b(fn, msg, digest_size=32),
                            hashlib.blake2b(msg, digest_size=32).hexdigest(),
                        )
                    key = rng.randbytes(64)
                    for length in (0, 3, 128, 300):
                        msg = rng.randbytes(length)
                        self.assertEqual(
                            _run_blake2b(fn, msg, key=key),
                            hashlib.blake2b(msg, key=key).hexdigest(),
                        )

    def test_tampered_variants_are_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong_rotation", "let vb2 = (vb ^ vc2) >>> 63", "let vb2 = (vb ^ vc2) >>> 62"),
            (
                "wrong_sigma",
                "load_perm(out p, m, 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3)",
                "load_perm(out p, m, 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  3,  5)",
            ),
            ("wrong_final_xor", "out_h[i] := h[i] ^ v[i] ^ v[i + 8]", "out_h[i] := h[i] ^ v[i]"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"blake2b_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="blake2b_compress", target="x86_64", verifier="both",
                    )


if __name__ == "__main__":
    unittest.main()
