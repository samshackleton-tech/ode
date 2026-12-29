#!/usr/bin/env python3
"""FIPS 197 table-free bitsliced AES-128 verified on x86-64 and AArch64.

    python3 examples/aes128/test_aes128.py

Packs and verifies `aes128_encrypt` on both targets with both standalone
verifiers (`accord-verify-lean` and `accord-verify-rust`), checks `trace == "nothing"`,
confirms that single-byte machine-code tampering and cryptographic source
mutations (wrong round constant, wrong S-box affine mask, dropped MixColumns
reduction term) are refused, and on Linux links the verified object and runs
it against FIPS 197 Appendix B, FIPS 197 Appendix C.1, NIST SP 800-38A
Section F.1.1 (ECB-AES128), and 50 randomized (key, plaintext) pairs checked
against an independent pure-Python FIPS 197 reference implementation.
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

SOURCE = HERE / "aes128.ode"
CONTRACT_ID = "ydccbxtnmzooaixndrr7f4jvvxu3wxb4lmjzf6lxdpdon2vnc2sq"

# Independent FIPS 197 AES-128 reference (standard GF(2^8) table form) for
# randomized cross-checking against the table-free bitsliced machine code.
_SBOX = (
    0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
    0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
    0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
    0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
    0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
    0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
    0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
    0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
    0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
    0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
    0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
    0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
    0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
    0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
    0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
    0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB, 0x16,
)
_RCON = (0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36)


def _xtime(a):
    return ((a << 1) ^ 0x1B) & 0xFF if (a & 0x80) else (a << 1)


def _ref_aes128(key, pt):
    rk = list(key)
    st = [pt[i] ^ rk[i] for i in range(16)]
    for rnd in range(10):
        st = [_SBOX[b] for b in st]
        st = [
            st[0], st[5], st[10], st[15],
            st[4], st[9], st[14], st[3],
            st[8], st[13], st[2], st[7],
            st[12], st[1], st[6], st[11],
        ]
        if rnd < 9:
            out = [0] * 16
            for c in range(4):
                a0, a1, a2, a3 = st[4 * c : 4 * c + 4]
                t = a0 ^ a1 ^ a2 ^ a3
                out[4 * c + 0] = a0 ^ t ^ _xtime(a0 ^ a1)
                out[4 * c + 1] = a1 ^ t ^ _xtime(a1 ^ a2)
                out[4 * c + 2] = a2 ^ t ^ _xtime(a2 ^ a3)
                out[4 * c + 3] = a3 ^ t ^ _xtime(a3 ^ a0)
            st = out
        nrk = [0] * 16
        nrk[0] = rk[0] ^ _SBOX[rk[13]] ^ _RCON[rnd]
        nrk[1] = rk[1] ^ _SBOX[rk[14]]
        nrk[2] = rk[2] ^ _SBOX[rk[15]]
        nrk[3] = rk[3] ^ _SBOX[rk[12]]
        for i in range(4, 16):
            nrk[i] = rk[i] ^ nrk[i - 4]
        rk = nrk
        st = [st[i] ^ rk[i] for i in range(16)]
    return bytes(st)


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


class Aes128Tests(unittest.TestCase):
    def test_verified_both_targets_and_fips197_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"aes128_{arch}_") as d:
                obj = Path(d) / "aes128.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="aes128_encrypt", target=arch, verifier="both"
                )
                self.assertEqual(res["verdict"], "shown", res)
                self.assertEqual(res["contract_b32"], CONTRACT_ID)
                self.assertEqual(res["obligations"]["trace"], "nothing")
                self.assertTrue(all(v["ok"] for v in res["verifiers"].values()), res)

                # Single-byte code tampering must be refused by both verifiers.
                raw = bytearray(obj.read_bytes())
                raw[_text_offset(raw)] ^= 0x01
                bad_audit = ode_audit.audit(bytes(raw), CONTRACT_ID, verifier="both")
                self.assertFalse(ode_audit.holds(bad_audit), bad_audit)

                if arch == native_arch:
                    so = Path(d) / "aes128.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(obj)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{CONTRACT_ID}")
                    fn.argtypes = [ctypes.POINTER(ctypes.c_uint8)] * 3
                    fn.restype = None

                    def enc(key_b, pt_b):
                        out = (ctypes.c_uint8 * 16)()
                        fn(out, (ctypes.c_uint8 * 16)(*key_b), (ctypes.c_uint8 * 16)(*pt_b))
                        return bytes(out)

                    # FIPS 197 Appendix B (Cipher Example) & Appendix C.1 (AES-128).
                    vectors = (
                        (
                            "2b7e151628aed2a6abf7158809cf4f3c",
                            "3243f6a8885a308d313198a2e0370734",
                            "3925841d02dc09fbdc118597196a0b32",
                        ),
                        (
                            "000102030405060708090a0b0c0d0e0f",
                            "00112233445566778899aabbccddeeff",
                            "69c4e0d86a7b0430d8cdb78070b4c55a",
                        ),
                        # NIST SP 800-38A Section F.1.1 (ECB-AES128.Encrypt).
                        (
                            "2b7e151628aed2a6abf7158809cf4f3c",
                            "6bc1bee22e409f96e93d7e117393172a",
                            "3ad77bb40d7a3660a89ecaf32466ef97",
                        ),
                        (
                            "2b7e151628aed2a6abf7158809cf4f3c",
                            "ae2d8a571e03ac9c9eb76fac45af8e51",
                            "f5d3d58503b9699de785895a96fdbaaf",
                        ),
                        (
                            "2b7e151628aed2a6abf7158809cf4f3c",
                            "30c81c46a35ce411e5fbc1191a0a52ef",
                            "43b1cd7f598ece23881b00e3ed030688",
                        ),
                        (
                            "2b7e151628aed2a6abf7158809cf4f3c",
                            "f69f2445df4f9b17ad2b417be66c3710",
                            "7b0c785e27e8ad3f8223207104725dd4",
                        ),
                    )
                    for k_hex, p_hex, c_hex in vectors:
                        self.assertEqual(enc(bytes.fromhex(k_hex), bytes.fromhex(p_hex)).hex(), c_hex)

                    # 50 randomized (key, plaintext) pairs vs pure-Python FIPS 197 reference.
                    rng = random.Random(20261229)
                    for _ in range(50):
                        k = rng.randbytes(16)
                        pt = rng.randbytes(16)
                        self.assertEqual(enc(k, pt), _ref_aes128(k, pt))

    def test_tampered_implementation_is_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong_rcon", "aes_round(p, 0x1b)", "aes_round(p, 0x1a)"),
            ("wrong_sbox_mask", "s[0] := t48 ^ (t60 ^ 0xffff)", "s[0] := t48 ^ (t60 ^ 0xfffe)"),
            ("wrong_mixcols_d7", "o[0] := d7 ^ q1_0 ^", "o[0] := q1_0 ^"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"aes128_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="aes128_encrypt", target="x86_64", verifier="rust",
                    )


if __name__ == "__main__":
    unittest.main()
