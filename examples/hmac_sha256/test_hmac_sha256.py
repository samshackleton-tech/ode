#!/usr/bin/env python3
"""RFC 2104 / RFC 4231 HMAC-SHA256 composed by contract hash.

    python3 examples/hmac_sha256/test_hmac_sha256.py

Demonstrates independent composition on both x86-64 and AArch64:
1. Bob compiles and proves `hmac_sha256` against only the SHA-256 block
   compression contract hash (`jveuzbvvtjy4tgkuh54lhg2ijb4ihmmbqniyavzu5mokkun5244q`),
   before Alice's SHA-256 object exists (`requires` lists that hash).
2. Alice independently compiles and proves `sha256_compress` from
   `examples/sha256/sha256.ode`.
3. `ode_link.join` composes Bob's and Alice's objects into one
   self-contained proof-carrying object verified `shown` by both
   `odeverify` (Lean 4) and `ode-verify2` (Rust) with zero remaining
   requirements.
4. Checks that single-byte `.text` tampering and wrong-algorithm source
   changes are refused, and on Linux links the composed object and runs
   it against all 7 RFC 4231 test vectors plus an 81-case key/message
   length grid compared with Python's `hmac` + `hashlib.sha256`.
"""
import ctypes
import hashlib
import hmac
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
import ode_link

SOURCE = HERE / "hmac_sha256.ode"
SHA256_DIR = ROOT / "examples" / "sha256"
SHA256_SOURCE = SHA256_DIR / "sha256.ode"
SHA256_ID = "jveuzbvvtjy4tgkuh54lhg2ijb4ihmmbqniyavzu5mokkun5244q"
CONTRACT_ID = "ozcrkuej6poodzxmq2zkxsyanstuitu33ftvvooqh5jogerxgf4q"

# All 7 RFC 4231 Section 4.2-4.8 official HMAC-SHA256 test vectors.
RFC4231_VECTORS = (
    (
        bytes.fromhex("0b" * 20),
        b"Hi There",
        "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
    ),
    (
        b"Jefe",
        b"what do ya want for nothing?",
        "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843",
    ),
    (
        bytes.fromhex("aa" * 20),
        bytes.fromhex("dd" * 50),
        "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe",
    ),
    (
        bytes.fromhex("0102030405060708090a0b0c0d0e0f10111213141516171819"),
        bytes.fromhex("cd" * 50),
        "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b",
    ),
    (
        bytes.fromhex("0c" * 20),
        b"Test With Truncation",
        "a3b6167473100ee06e0c796c2955552b",
    ),
    (
        bytes.fromhex("aa" * 131),
        b"Test Using Larger Than Block-Size Key - Hash Key First",
        "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
    ),
    (
        bytes.fromhex("aa" * 131),
        b"This is a test using a larger than block-size key and a larger "
        b"than block-size data. The key needs to be hashed before being "
        b"used by the HMAC algorithm.",
        "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2",
    ),
)


def _text_offset(elf_bytes):
    e_shoff = struct.unpack_from("<Q", elf_bytes, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", elf_bytes, 58)
    str_sh = e_shoff + e_shstrndx * e_shentsize
    str_off, str_sz = struct.unpack_from("<QQ", elf_bytes, str_sh + 24)
    shstr = elf_bytes[str_off : str_off + str_sz]
    for i in range(e_shnum):
        sh = e_shoff + i * e_shentsize
        sh_name = struct.unpack_from("<I", elf_bytes, sh)[0]
        end = shstr.index(b"\x00", sh_name)
        if shstr[sh_name:end] == b".text":
            return struct.unpack_from("<QQ", elf_bytes, sh + 24)
    raise AssertionError("no .text section")


class HmacSha256Tests(unittest.TestCase):
    def test_independent_composition_and_rfc4231_vectors(self):
        with TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            # Offer only the SHA-256 contract text (no SHA-256 object yet).
            can = ode_canon.canonicalize_file(str(SHA256_SOURCE), contract_name="sha256_compress")
            cid = ode_canon.blake3_b32(can["canonical"].encode())
            self.assertEqual(cid, SHA256_ID)
            (tmp / f"{cid}.acc").write_text(can["canonical"])
            stores = [str(tmp), str(SHA256_DIR)]

            composed_objs = {}
            for target in ("x86_64", "arm64"):
                bob = tmp / f"hmac_{target}.o"
                rb = ode_audit.pack_verified(
                    str(SOURCE), str(bob), fn_name="hmac_sha256",
                    target=target, c_abi=True, verifier="both", stores=stores,
                )
                self.assertEqual(rb["contract_b32"], CONTRACT_ID)
                self.assertEqual(rb["requires"], [SHA256_ID])

                alice = tmp / f"sha256_{target}.o"
                ra = ode_audit.pack_verified(
                    str(SHA256_SOURCE), str(alice), fn_name="sha256_compress",
                    target=target, c_abi=True, verifier="both",
                )
                self.assertEqual(ra["verdict"], "shown")
                self.assertEqual(ra["contract_b32"], SHA256_ID)

                composed = tmp / f"hmac_full_{target}.o"
                j = ode_link.join([bob.read_bytes(), alice.read_bytes()], str(composed), verifier="both")
                self.assertEqual(j["verdict"], "shown", (target, j))
                self.assertEqual(j["contract_b32"], CONTRACT_ID)
                for name, v in j["verifiers"].items():
                    self.assertTrue(v["ok"], (target, name, v))
                composed_objs[target] = composed

            # Flipping a single byte of machine code in the composed object must be refused.
            raw = bytearray(composed_objs["x86_64"].read_bytes())
            t_off, t_sz = _text_offset(raw)
            raw[t_off + t_sz // 2] ^= 0x01
            bad = ode_audit.audit(bytes(raw), CONTRACT_ID, verifier="both")
            self.assertNotEqual(bad["verdict"], "shown")
            for name, v in bad["verifiers"].items():
                self.assertFalse(v["ok"], (name, v))

            # Native Linux C-ABI execution against RFC 4231 + 81-case length grid.
            arch_map = {"x86_64": "x86_64", "amd64": "x86_64", "aarch64": "arm64", "arm64": "arm64"}
            native = arch_map.get(platform.machine().lower())
            if sys.platform == "linux" and native in composed_objs:
                so = tmp / "libhmac_sha256.so"
                subprocess.run(
                    ["cc", "-shared", "-Wl,-z,noexecstack", str(composed_objs[native]), "-o", str(so)],
                    check=True,
                )
                lib = ctypes.CDLL(str(so))
                fn = getattr(lib, f"accord_{CONTRACT_ID}")
                fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]
                fn.restype = None

                def run_hmac(key: bytes, msg: bytes) -> str:
                    out = (ctypes.c_uint8 * 32)()
                    kbuf = (ctypes.c_uint8 * max(len(key), 1))()
                    if key:
                        ctypes.memmove(kbuf, key, len(key))
                    mbuf = (ctypes.c_uint8 * max(len(msg), 1))()
                    if msg:
                        ctypes.memmove(mbuf, msg, len(msg))
                    fn(out, kbuf, len(key), mbuf, len(msg))
                    return bytes(out).hex()

                for idx, (key, msg, prefix) in enumerate(RFC4231_VECTORS, 1):
                    got = run_hmac(key, msg)
                    exp = hmac.new(key, msg, hashlib.sha256).hexdigest()
                    self.assertEqual(got, exp, f"RFC 4231 case {idx}")
                    self.assertTrue(got.startswith(prefix), f"RFC 4231 case {idx}")

                rng = random.Random(20261228)
                for kl in (0, 1, 20, 55, 56, 63, 64, 65, 131):
                    for ml in (0, 1, 55, 56, 63, 64, 65, 128, 200):
                        key, msg = rng.randbytes(kl), rng.randbytes(ml)
                        self.assertEqual(
                            run_hmac(key, msg),
                            hmac.new(key, msg, hashlib.sha256).hexdigest(),
                            f"kl={kl}, ml={ml}",
                        )

    def test_tampered_source_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong ipad constant", "make_pad(out pad, k0, 0x36)", "make_pad(out pad, k0, 0x37)"),
            ("wrong opad constant", "make_pad(out pad, k0, 0x5c)", "make_pad(out pad, k0, 0x5d)"),
            ("wrong outer bit length", "blk[62] := 3", "blk[62] := 2"),
        )
        with TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            can = ode_canon.canonicalize_file(str(SHA256_SOURCE), contract_name="sha256_compress")
            cid = ode_canon.blake3_b32(can["canonical"].encode())
            (tmp / f"{cid}.acc").write_text(can["canonical"])
            stores = [str(tmp), str(SHA256_DIR)]
            for label, old, new in mutations:
                self.assertIn(old, src, label)
                mut = tmp / "mut.ode"
                mut.write_text(src.replace(old, new, 1))
                with self.assertRaises(ode_audit.PackProofError, msg=label):
                    ode_audit.pack_verified(
                        str(mut), str(tmp / "mut.o"),
                        fn_name="hmac_sha256", target="x86_64",
                        c_abi=True, verifier="both", stores=stores,
                    )


if __name__ == "__main__":
    unittest.main()
