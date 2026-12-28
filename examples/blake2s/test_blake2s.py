#!/usr/bin/env python3
"""RFC 7693 BLAKE2s block compression verified on x86-64 and AArch64.

    python3 examples/blake2s/test_blake2s.py

Packs and verifies `blake2s_compress` on both targets with both verifiers
(`odeverify` and `ode-verify2`), checks that tampered binaries and sources
are refused, and on Linux links the verified object and runs it against
RFC 7693 test vectors and randomized multi-block inputs compared with
`hashlib.blake2s`.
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

SOURCE = HERE / "blake2s.ode"
CONTRACT_ID = "kufwun2dh6batqdwwr2h2gzj6ozw2kwpy6dmvku3mcswubo2ybgq"

BLAKE2S_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)

# RFC 7693 Appendix B / standard BLAKE2s-256 test vectors.
RFC7693_VECTORS = (
    (b"", "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9"),
    (b"abc", "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"),
    (
        b"The quick brown fox jumps over the lazy dog",
        "606beeec743ccbeff6cbcdf5d5302aa855c256c29b88c8ed331ea1a6bf3c8812",
    ),
    (
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
        hashlib.blake2s(
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
            b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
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


def _run_blake2s_256(fn, msg):
    h = list(BLAKE2S_IV)
    h[0] ^= 0x01010020  # digest_size=32, fanout=1, depth=1
    state = (ctypes.c_uint32 * 8)(*h)
    out = (ctypes.c_uint32 * 8)()
    blocks = [msg[i : i + 64] for i in range(0, len(msg), 64)] if msg else [b""]
    total = 0
    for idx, blk in enumerate(blocks):
        total += len(blk)
        padded = blk.ljust(64, b"\x00")
        last = 0xFFFFFFFF if idx == len(blocks) - 1 else 0
        fn(out, state, (ctypes.c_uint8 * 64)(*padded), total & 0xFFFFFFFF, total >> 32, last)
        for j in range(8):
            state[j] = out[j]
    return struct.pack("<8I", *state).hex()


class Blake2sTests(unittest.TestCase):
    def test_verified_both_targets_and_rfc7693_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"blake2s_{arch}_") as d:
                obj = Path(d) / "blake2s.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="blake2s_compress", target=arch, c_abi=True, verifier="both"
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
                    so = Path(d) / "blake2s.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(obj)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{CONTRACT_ID}")
                    fn.argtypes = [
                        ctypes.POINTER(ctypes.c_uint32),
                        ctypes.POINTER(ctypes.c_uint32),
                        ctypes.POINTER(ctypes.c_uint8),
                        ctypes.c_uint32,
                        ctypes.c_uint32,
                        ctypes.c_uint32,
                    ]
                    fn.restype = None

                    for msg, expected in RFC7693_VECTORS:
                        self.assertEqual(_run_blake2s_256(fn, msg), expected)

                    rng = random.Random(20261228)
                    for length in (1, 17, 63, 64, 65, 127, 128, 129, 255, 512, 1000):
                        msg = rng.randbytes(length)
                        self.assertEqual(_run_blake2s_256(fn, msg), hashlib.blake2s(msg).hexdigest())

    def test_tampered_variants_are_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong_rotation", "let vb2 = (vb ^ vc2) >>> 7", "let vb2 = (vb ^ vc2) >>> 8"),
            (
                "wrong_sigma",
                "load_perm(out p, m, 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3)",
                "load_perm(out p, m, 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  3,  5)",
            ),
            ("wrong_final_xor", "out_h[i] := h[i] ^ v[i] ^ v[i + 8]", "out_h[i] := h[i] ^ v[i]"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"blake2s_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ode_audit.PackProofError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="blake2s_compress", target="x86_64", c_abi=True, verifier="both",
                    )


if __name__ == "__main__":
    unittest.main()
