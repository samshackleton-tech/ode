#!/usr/bin/env python3
"""FIPS 202 Keccak-f[1600] / SHA-3 permutation verified on x86-64 and AArch64.

    python3 examples/sha3/test_sha3.py

Packs and verifies `keccak_f1600` on both targets with both verifiers
(`accord-verify-lean` and `accord-verify-rust`), checks that tampered binaries and sources
are refused, and on Linux links the verified object and runs all six
FIPS 202 standards (SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128,
and SHAKE256) against official vectors and randomized multi-block /
multi-squeeze inputs compared with Python's `hashlib`.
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

SOURCE = HERE / "keccak_f1600.ode"
CONTRACT_ID = "nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq"

# Official FIPS 202 test vectors for all six sponge instantiations.
FIPS202_VECTORS = (
    # (rate, domain_suffix, out_len, msg, expected_hex)
    (144, 0x06, 28, b"", "6b4e03423667dbb73b6e15454f0eb1abd4597f9a1b078e3f5b5a6bc7"),
    (144, 0x06, 28, b"abc", "e642824c3f8cf24ad09234ee7d3c766fc9a3a5168d0c94ad73b46fdf"),
    (136, 0x06, 32, b"", "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
    (136, 0x06, 32, b"abc", "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"),
    (
        104, 0x06, 48, b"",
        "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2a"
        "c3713831264adb47fb6bd1e058d5f004",
    ),
    (
        104, 0x06, 48, b"abc",
        "ec01498288516fc926459f58e2c6ad8df9b473cb0fc08c2596da7cf0e49be4b2"
        "98d88cea927ac7f539f1edf228376d25",
    ),
    (
        72, 0x06, 64, b"",
        "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
        "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26",
    ),
    (
        72, 0x06, 64, b"abc",
        "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
        "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0",
    ),
    (168, 0x1F, 32, b"", "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"),
    (168, 0x1F, 32, b"abc", "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"),
    (
        136, 0x1F, 64, b"",
        "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        "d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be",
    ),
    (
        136, 0x1F, 64, b"abc",
        "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
        "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4",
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


def _run_sponge(fn, msg, rate, suffix, out_len):
    st = (ctypes.c_uint64 * 25)(*([0] * 25))
    pad = bytearray(msg)
    pad.append(suffix)
    while len(pad) % rate != 0:
        pad.append(0)
    pad[-1] ^= 0x80
    for off in range(0, len(pad), rate):
        for i in range(rate // 8):
            st[i] ^= struct.unpack_from("<Q", pad, off + 8 * i)[0]
        fn(st)
    out = bytearray()
    while len(out) < out_len:
        out.extend(struct.pack("<25Q", *st)[:rate])
        if len(out) < out_len:
            fn(st)
    return bytes(out[:out_len]).hex()


class Sha3Tests(unittest.TestCase):
    def test_verified_both_targets_and_fips202_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"sha3_{arch}_") as d:
                obj = Path(d) / "keccak.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="keccak_f1600", target=arch, verifier="both"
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
                    so = Path(d) / "keccak.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(obj)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{CONTRACT_ID}")
                    fn.argtypes = [ctypes.POINTER(ctypes.c_uint64)]
                    fn.restype = None

                    for rate, suffix, out_len, msg, expected in FIPS202_VECTORS:
                        self.assertEqual(_run_sponge(fn, msg, rate, suffix, out_len), expected)

                    rng = random.Random(20261229)
                    for length in (1, 71, 72, 73, 135, 136, 137, 168, 255, 512):
                        msg = rng.randbytes(length)
                        self.assertEqual(_run_sponge(fn, msg, 144, 0x06, 28), hashlib.sha3_224(msg).hexdigest())
                        self.assertEqual(_run_sponge(fn, msg, 136, 0x06, 32), hashlib.sha3_256(msg).hexdigest())
                        self.assertEqual(_run_sponge(fn, msg, 104, 0x06, 48), hashlib.sha3_384(msg).hexdigest())
                        self.assertEqual(_run_sponge(fn, msg, 72, 0x06, 64), hashlib.sha3_512(msg).hexdigest())
                        self.assertEqual(_run_sponge(fn, msg, 168, 0x1F, 200), hashlib.shake_128(msg).hexdigest(200))
                        self.assertEqual(_run_sponge(fn, msg, 136, 0x1F, 200), hashlib.shake_256(msg).hexdigest(200))

    def test_tampered_variants_are_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong_theta", "let d0 = c4 ^ (c1 >>> 63)", "let d0 = c4 ^ (c1 >>> 62)"),
            ("wrong_rho", "b[1]  := a[6]  >>> 20", "b[1]  := a[6]  >>> 21"),
            ("wrong_rc", "rcs[0]  := 0x0000000000000001", "rcs[0]  := 0x0000000000000003"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"sha3_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="keccak_f1600", target="x86_64", verifier="both",
                    )


if __name__ == "__main__":
    unittest.main()
