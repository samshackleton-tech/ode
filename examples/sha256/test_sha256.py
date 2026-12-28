#!/usr/bin/env python3
"""FIPS 180-4 SHA-256 block compression verified on x86-64 and AArch64.

    python3 examples/sha256/test_sha256.py

Packs and verifies `sha256_compress` on both targets with both verifiers
(`odeverify` and `ode-verify2`), checks that tampered variants are refused,
and on Linux links the verified object and runs it against FIPS 180-4 test
vectors and randomized multi-block inputs compared with `hashlib.sha256`.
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
import ode_canon

SOURCE = HERE / "sha256.ode"
CONTRACT_ID = "jveuzbvvtjy4tgkuh54lhg2ijb4ihmmbqniyavzu5mokkun5244q"

SHA256_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)

# FIPS 180-4 / NIST CAVP standard test vectors (empty, 1-block, 2-block).
FIPS_VECTORS = (
    (b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    (b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    (
        b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
    ),
    (
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
    ),
)


def _pad_sha256(msg):
    """Pad `msg` to a whole number of 64-byte FIPS 180-4 blocks."""
    bit_len = len(msg) * 8
    out = bytearray(msg)
    out.append(0x80)
    while len(out) % 64 != 56:
        out.append(0)
    out.extend(struct.pack(">Q", bit_len))
    return bytes(out)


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


class Sha256Tests(unittest.TestCase):
    def test_verified_both_targets_and_fips180_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"sha256_{arch}_") as d:
                obj = Path(d) / "sha256.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="sha256_compress", target=arch, c_abi=True, verifier="both"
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
                    fn.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
                    fn.restype = None

                    def sha256_hash(msg):
                        state = ctypes.create_string_buffer(struct.pack("<8I", *SHA256_IV), 32)
                        padded = _pad_sha256(msg)
                        for off in range(0, len(padded), 64):
                            fn(state, padded[off : off + 64])
                        words = struct.unpack("<8I", state.raw)
                        return b"".join(struct.pack(">I", w) for w in words).hex()

                    for msg, expected in FIPS_VECTORS:
                        self.assertEqual(sha256_hash(msg), expected)

                    rng = random.Random(1804)
                    for size in (0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 255, 500, 1000):
                        msg = rng.randbytes(size)
                        self.assertEqual(sha256_hash(msg), hashlib.sha256(msg).hexdigest())

    def test_tampered_variants_are_refused(self):
        src = SOURCE.read_text(encoding="utf-8")
        mutations = (
            ("fifteen schedule shifts", "for i in 0..16 invariant w == window_at(old(w), i)",
             "for i in 0..15 invariant w == window_at(old(w), i)"),
            ("wrong rotation", "(e >>> 6) ^ (e >>> 11)", "(e >>> 7) ^ (e >>> 11)"),
            ("wrong round constant", "do_round(s, w[0],  0x428a2f98)", "do_round(s, w[0],  0x428a2f99)"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            bad = src.replace(old, new, 1)
            for arch in ("x86_64", "arm64"):
                with self.subTest(mutation=label, arch=arch), TemporaryDirectory(prefix="sha256_bad_") as d:
                    bad_src = Path(d) / "bad.ode"
                    bad_src.write_text(bad, encoding="utf-8")
                    with self.assertRaises(ode_audit.PackProofError) as ctx:
                        ode_audit.pack_verified(
                            str(bad_src), str(Path(d) / "bad.o"), fn_name="sha256_compress", target=arch, c_abi=True, verifier="both"
                        )
                    self.assertIn("refused with a proof", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
