#!/usr/bin/env python3
"""FIPS 202 variable-length SHA3-256 composed by contract hash with Keccak-f[1600].

    python3 examples/sha3_256/test_sha3_256.py

Proves Bob's variable-length `sha3_256` against only the 52-char Accord
contract ID of `keccak_f1600` (`nrhn2y7x...`) before Alice compiles any
Keccak-f[1600] machine code, joins both objects via `ode_link.join` with
no re-proving on x86-64 and AArch64, audits the linked objects with both
verifiers (`accord-verify-lean` and `accord-verify-rust`), checks tamper refusal on both
machine code and source, and on Linux executes the linked library natively
against FIPS 202 SHA3-256 vectors and randomized lengths 0..1000 bytes.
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
import ode_link

BOB_SOURCE = HERE / "sha3_256.ode"
ALICE_SOURCE = ROOT / "examples" / "sha3" / "keccak_f1600.ode"

SHA3_256_ID = "5mx3yduytc6wyqdefoo2pertum3rklogqjr5y3htr5f4pu4qo3jq"
KECCAK_ID = "nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq"

# Official FIPS 202 SHA3-256 vectors (empty, "abc", 448-bit, 896-bit, rate boundaries).
FIPS202_SHA3_256_VECTORS = (
    (b"", "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
    (b"abc", "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"),
    (
        b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "41c0dba2a9d6240849100376a8235e2c82e1b9998a999e21db32dd97496d3376",
    ),
    (
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
        "916f6061fe879741ca6469b43971dfdb28b1a32dc36cb3254e812be27aad1d18",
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


class Sha3256ComposeTests(unittest.TestCase):
    def test_bob_before_alice_link_and_native_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"sha3_256_{arch}_") as d:
                bob_o = Path(d) / "sha3_256.o"
                alice_o = Path(d) / "keccak.o"
                linked_o = Path(d) / "linked.o"

                # 1. Bob proves SHA3-256 against only the Keccak-f[1600] contract hash.
                r_bob = ode_audit.pack_verified(
                    str(BOB_SOURCE), str(bob_o),
                    fn_name="sha3_256", target=arch, verifier="both",
                    stores=[str(HERE)],
                )
                self.assertEqual(r_bob["contract_b32"], SHA3_256_ID)
                self.assertTrue(all(v["ok"] for v in r_bob["verifiers"].values()), r_bob)
                self.assertIn(KECCAK_ID, r_bob["requires"])

                # 2. Alice independently compiles and proves Keccak-f[1600].
                r_alice = ode_audit.pack_verified(
                    str(ALICE_SOURCE), str(alice_o),
                    fn_name="keccak_f1600", target=arch, verifier="both",
                )
                self.assertEqual(r_alice["verdict"], "shown", r_alice)
                self.assertEqual(r_alice["contract_b32"], KECCAK_ID)

                # 3. Carol joins both objects with no re-proving and audits with both verifiers.
                ode_link.join([bob_o.read_bytes(), alice_o.read_bytes()], str(linked_o), verifier="both")
                linked_bytes = linked_o.read_bytes()
                aud = ode_audit.audit(linked_bytes, SHA3_256_ID, verifier="both")
                self.assertTrue(ode_audit.holds(aud), aud)

                # 4. Single-byte machine-code tampering must be refused by both verifiers.
                bad = bytearray(linked_bytes)
                bad[_text_offset(bad)] ^= 0x01
                bad_aud = ode_audit.audit(bytes(bad), SHA3_256_ID, verifier="both")
                self.assertFalse(ode_audit.holds(bad_aud), bad_aud)

                if arch == native_arch:
                    so = Path(d) / "sha3_256.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(linked_o)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{SHA3_256_ID}")
                    fn.argtypes = [
                        ctypes.POINTER(ctypes.c_uint8),
                        ctypes.POINTER(ctypes.c_uint8),
                        ctypes.c_uint64,
                    ]
                    fn.restype = None

                    def run(msg):
                        out = (ctypes.c_uint8 * 32)()
                        buf = (ctypes.c_uint8 * max(1, len(msg)))(*msg)
                        fn(out, buf, len(msg))
                        return bytes(out).hex()

                    for msg, expected in FIPS202_SHA3_256_VECTORS:
                        self.assertEqual(run(msg), expected)

                    rng = random.Random(20261229)
                    for length in (1, 17, 134, 135, 136, 137, 271, 272, 273, 500, 1000):
                        msg = rng.randbytes(length)
                        self.assertEqual(run(msg), hashlib.sha3_256(msg).hexdigest(), length)

    def test_tampered_sponge_variants_are_refused(self):
        src = BOB_SOURCE.read_text()
        mutations = (
            ("wrong_domain_pad", "blk[j] := 0x06", "blk[j] := 0x01"),
            ("wrong_end_bit", "blk[135] := 0x86", "blk[135] := 0x80"),
            ("wrong_rate_step", "off := off + 136", "off := off + 128"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"sha3_256_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="sha3_256", target="x86_64", verifier="both",
                        stores=[str(HERE)],
                    )


if __name__ == "__main__":
    unittest.main()
