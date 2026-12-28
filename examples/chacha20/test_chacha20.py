#!/usr/bin/env python3
"""RFC 8439 ChaCha20 block function verified on x86-64 and AArch64.

    python3 examples/chacha20/test_chacha20.py

Packs and verifies `chacha20_block` on both targets with both verifiers
(`odeverify` and `ode-verify2`), checks that tampered variants are refused,
and on x86-64 Linux links the verified object and runs it against the
RFC 8439 Section 2.3.2 and 2.4.2 test vectors plus randomized inputs.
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
import ode_canon

SOURCE = HERE / "chacha20.ode"
CONTRACT_ID = "dradunhwcyrrbvstjis2qan34iplkfetm3neepar5u34zgsthjsq"

# RFC 8439 Section 2.3.2 block test vector.
RFC_232_KEY = bytes(range(32))
RFC_232_COUNTER = 1
RFC_232_NONCE = bytes.fromhex("000000090000004a00000000")
RFC_232_BLOCK = bytes.fromhex(
    "10f1e7e4d13b5915500fdd1fa32071c4"
    "c7d1f4c733c068030422aa9ac3d46c4e"
    "d2826446079faa0914c2d705d98b02a2"
    "b5129cd1de164eb9cbd083e8a2503c4e"
)

# RFC 8439 Section 2.4.2 encryption test vector (two 64-byte blocks).
RFC_242_KEY = bytes(range(32))
RFC_242_NONCE = bytes.fromhex("000000000000004a00000000")
RFC_242_PLAINTEXT = (
    b"Ladies and Gentlemen of the class of '99: "
    b"If I could offer you only one tip for the future, sunscreen would be it."
)
RFC_242_CIPHERTEXT = bytes.fromhex(
    "6e2e359a2568f98041ba0728dd0d6981"
    "e97e7aec1d4360c20a27afccfd9fae0b"
    "f91b65c5524733ab8f593dabcd62b357"
    "1639d624e65152ab8f530c359f0861d8"
    "07ca0dbf500d6a6156a38e088a22b65e"
    "52bc514d16ccf806818ce91ab7793736"
    "5af90bbf74a35be6b40b8eedf2785e42"
    "874d"
)


def _rotl32(v, c):
    return ((v << c) & 0xFFFFFFFF) | (v >> (32 - c))


def _qr(x, a, b, c, d):
    x[a] = (x[a] + x[b]) & 0xFFFFFFFF
    x[d] = _rotl32(x[d] ^ x[a], 16)
    x[c] = (x[c] + x[d]) & 0xFFFFFFFF
    x[b] = _rotl32(x[b] ^ x[c], 12)
    x[a] = (x[a] + x[b]) & 0xFFFFFFFF
    x[d] = _rotl32(x[d] ^ x[a], 8)
    x[c] = (x[c] + x[d]) & 0xFFFFFFFF
    x[b] = _rotl32(x[b] ^ x[c], 7)


def _ref_block(key_bytes, counter, nonce_bytes):
    consts = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574]
    state = consts + list(struct.unpack("<8I", key_bytes)) + [counter] + list(struct.unpack("<3I", nonce_bytes))
    w = state[:]
    for _ in range(10):
        _qr(w, 0, 4, 8, 12)
        _qr(w, 1, 5, 9, 13)
        _qr(w, 2, 6, 10, 14)
        _qr(w, 3, 7, 11, 15)
        _qr(w, 0, 5, 10, 15)
        _qr(w, 1, 6, 11, 12)
        _qr(w, 2, 7, 8, 13)
        _qr(w, 3, 4, 9, 14)
    return struct.pack("<16I", *((w[i] + state[i]) & 0xFFFFFFFF for i in range(16)))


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


class ChaCha20Tests(unittest.TestCase):
    def test_verified_both_targets_and_rfc8439_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"chacha20_{arch}_") as d:
                obj = Path(d) / "chacha20.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="chacha20_block", target=arch, c_abi=True, verifier="both"
                )
                self.assertEqual(res["verdict"], "shown", res)
                self.assertEqual(res["contract_b32"], CONTRACT_ID)
                self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

                # Tampering with a single byte of machine code must be refused by both verifiers.
                raw = bytearray(obj.read_bytes())
                raw[_text_offset(raw)] ^= 0x01
                bad_audit = ode_audit.audit(bytes(raw), CONTRACT_ID, verifier="both")
                self.assertFalse(ode_audit.holds(bad_audit), bad_audit)
                self.assertTrue(all(not v["ok"] for v in bad_audit["verifiers"].values()), bad_audit)

                if native_arch == arch:
                    shared = obj.with_suffix(".so")
                    subprocess.run(["cc", "-shared", "-o", shared, obj], check=True)
                    fn = getattr(ctypes.CDLL(str(shared)), ode_canon.accord_symbol(CONTRACT_ID))
                    fn.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32, ctypes.c_char_p]
                    fn.restype = None

                    def run_block(key_bytes, counter, nonce_bytes):
                        out = ctypes.create_string_buffer(64)
                        fn(out, key_bytes, counter, nonce_bytes)
                        return out.raw

                    self.assertEqual(run_block(RFC_232_KEY, RFC_232_COUNTER, RFC_232_NONCE), RFC_232_BLOCK)
                    ks = run_block(RFC_242_KEY, 1, RFC_242_NONCE) + run_block(RFC_242_KEY, 2, RFC_242_NONCE)
                    ct = bytes(a ^ b for a, b in zip(RFC_242_PLAINTEXT, ks))
                    self.assertEqual(ct, RFC_242_CIPHERTEXT)

                    rng = random.Random(8439)
                    for _ in range(20):
                        k = rng.randbytes(32)
                        c = rng.randrange(1 << 32)
                        n = rng.randbytes(12)
                        self.assertEqual(run_block(k, c, n), _ref_block(k, c, n))

    def test_tampered_variants_are_refused(self):
        src = SOURCE.read_text(encoding="utf-8")
        mutations = (
            ("nine double-rounds", "for i in 0..10 invariant", "for i in 0..9 invariant"),
            ("wrong rotation", "d := (d ^ a) >>> 16", "d := (d ^ a) >>> 15"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            bad = src.replace(old, new, 1)
            for arch in ("x86_64", "arm64"):
                with self.subTest(mutation=label, arch=arch), TemporaryDirectory(prefix="chacha20_bad_") as d:
                    bad_src = Path(d) / "bad.ode"
                    bad_src.write_text(bad, encoding="utf-8")
                    with self.assertRaises(ode_audit.PackProofError) as ctx:
                        ode_audit.pack_verified(
                            str(bad_src), str(Path(d) / "bad.o"), fn_name="chacha20_block", target=arch, c_abi=True, verifier="both"
                        )
                    self.assertIn("refused with a proof", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
