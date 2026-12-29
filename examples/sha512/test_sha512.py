#!/usr/bin/env python3
"""FIPS 180-4 SHA-512 / SHA-384 block compression verified on x86-64 and AArch64.

    python3 examples/sha512/test_sha512.py

Packs and verifies `sha512_compress` on both targets with both verifiers
(`accord-verify-lean` and `accord-verify-rust`), checks that tampered binaries and sources
are refused, and on Linux links the verified object and runs it against
FIPS 180-4 SHA-512 and SHA-384 test vectors plus randomized multi-block
inputs compared with `hashlib.sha512` and `hashlib.sha384`.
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

SOURCE = HERE / "sha512.ode"
CONTRACT_ID = "pvhc5sj6jwdwgbsil5v3vpdizn25kbdfmsulgcid3vz55qjliopa"

SHA512_IV = (
    0x6A09E667F3BCC908, 0xBB67AE8584CAA73B,
    0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
    0x510E527FADE682D1, 0x9B05688C2B3E6C1F,
    0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179,
)
SHA384_IV = (
    0xCBBB9D5DC1059ED8, 0x629A292A367CD507,
    0x9159015A3070DD17, 0x152FECD8F70E5939,
    0x67332667FFC00B31, 0x8EB44A8768581511,
    0xDB0C2E0D64F98FA7, 0x47B5481DBEFA4FA4,
)

FIPS_MSG_112 = (
    b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
    b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
)

SHA512_VECTORS = (
    (
        b"",
        "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
        "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e",
    ),
    (
        b"abc",
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
        "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
    ),
    (
        FIPS_MSG_112,
        "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
        "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909",
    ),
)

SHA384_VECTORS = (
    (
        b"",
        "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da"
        "274edebfe76f65fbd51ad2f14898b95b",
    ),
    (
        b"abc",
        "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed"
        "8086072ba1e7cc2358baeca134c825a7",
    ),
    (
        FIPS_MSG_112,
        "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712"
        "fcc7c71a557e2db966c3e9fa91746039",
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


def _run_sha2_64(fn, msg, iv, digest_bytes):
    pad_len = (112 - (len(msg) + 1) % 128) % 128
    padded = msg + b"\x80" + (b"\x00" * pad_len) + struct.pack(">QQ", 0, len(msg) * 8)
    state = (ctypes.c_uint64 * 8)(*iv)
    out = (ctypes.c_uint64 * 8)()
    for off in range(0, len(padded), 128):
        blk = (ctypes.c_uint8 * 128)(*padded[off : off + 128])
        fn(out, state, blk)
        for j in range(8):
            state[j] = out[j]
    return struct.pack(">8Q", *state)[:digest_bytes].hex()


class Sha512Tests(unittest.TestCase):
    def test_verified_both_targets_and_fips180_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"sha512_{arch}_") as d:
                obj = Path(d) / "sha512.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="sha512_compress", target=arch, verifier="both"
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
                    so = Path(d) / "sha512.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(obj)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{CONTRACT_ID}")
                    fn.argtypes = [
                        ctypes.POINTER(ctypes.c_uint64),
                        ctypes.POINTER(ctypes.c_uint64),
                        ctypes.POINTER(ctypes.c_uint8),
                    ]
                    fn.restype = None

                    for msg, expected in SHA512_VECTORS:
                        self.assertEqual(_run_sha2_64(fn, msg, SHA512_IV, 64), expected)
                    for msg, expected in SHA384_VECTORS:
                        self.assertEqual(_run_sha2_64(fn, msg, SHA384_IV, 48), expected)

                    rng = random.Random(20261229)
                    for length in (1, 17, 111, 112, 113, 127, 128, 129, 255, 512, 1000):
                        msg = rng.randbytes(length)
                        self.assertEqual(
                            _run_sha2_64(fn, msg, SHA512_IV, 64),
                            hashlib.sha512(msg).hexdigest(),
                        )
                        self.assertEqual(
                            _run_sha2_64(fn, msg, SHA384_IV, 48),
                            hashlib.sha384(msg).hexdigest(),
                        )

    def test_tampered_variants_are_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong_rotation", "(a >>> 39)", "(a >>> 38)"),
            ("wrong_constant", "k[0]  := 0x428a2f98d728ae22", "k[0]  := 0x428a2f98d728ae23"),
            ("wrong_schedule", "(w14 >> 6)", "(w14 >> 7)"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"sha512_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="sha512_compress", target="x86_64", verifier="both",
                    )


if __name__ == "__main__":
    unittest.main()
