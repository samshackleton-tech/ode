#!/usr/bin/env python3
"""RFC 7748 X25519 elliptic-curve Diffie-Hellman verified on x86-64 and AArch64.

    python3 examples/x25519/test_x25519.py

Packs and verifies `x25519` on both targets with both verifiers (`accord-verify-lean`
and `accord-verify-rust`), checks that single-byte machine-code tampering and
cryptographic implementation bugs (wrong `a24` constant, dropped scalar
clamping, broken constant-time swap) are refused, and on Linux links the
verified object and runs it against all RFC 7748 §5.2 vectors (including
1,000 iterated multiplications), §6.1 Alice-Bob key exchange, low-order /
non-canonical curve points, and 20 randomized Diffie-Hellman exchanges.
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

SOURCE = HERE / "x25519.ode"
CONTRACT_ID = "2z6xtvfer4rdt2zfwupuiwvmoyrb4privjf6totz7jkg2zk4w3pq"
PRIME = (1 << 255) - 19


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


class X25519Tests(unittest.TestCase):
    def test_verified_both_targets_and_rfc7748_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"x25519_{arch}_") as d:
                obj = Path(d) / "x25519.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="x25519", target=arch, verifier="both"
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
                    so = Path(d) / "x25519.so"
                    subprocess.run(["cc", "-shared", "-o", str(so), str(obj)], check=True)
                    lib = ctypes.CDLL(str(so))
                    fn = getattr(lib, f"accord_{CONTRACT_ID}")
                    fn.argtypes = [ctypes.POINTER(ctypes.c_uint8)] * 3
                    fn.restype = None

                    def x25519(scalar_b, u_b):
                        out = (ctypes.c_uint8 * 32)()
                        fn(out, (ctypes.c_uint8 * 32)(*scalar_b), (ctypes.c_uint8 * 32)(*u_b))
                        return bytes(out)

                    # RFC 7748 Section 5.2 test vectors.
                    self.assertEqual(
                        x25519(
                            bytes.fromhex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"),
                            bytes.fromhex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"),
                        ).hex(),
                        "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
                    )
                    self.assertEqual(
                        x25519(
                            bytes.fromhex("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d"),
                            bytes.fromhex("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"),
                        ).hex(),
                        "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957",
                    )

                    # RFC 7748 Section 5.2 iterated vector (1 and 1,000 iterations).
                    k = bytes([9] + [0] * 31)
                    u = bytes([9] + [0] * 31)
                    for it in range(1, 1001):
                        nxt = x25519(k, u)
                        k, u = nxt, k
                        if it == 1:
                            self.assertEqual(
                                k.hex(),
                                "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079",
                            )
                    self.assertEqual(
                        k.hex(),
                        "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51",
                    )

                    # RFC 7748 Section 6.1 Alice-Bob Diffie-Hellman key exchange.
                    a_priv = bytes.fromhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
                    b_priv = bytes.fromhex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
                    base = bytes([9] + [0] * 31)
                    a_pub = x25519(a_priv, base)
                    b_pub = x25519(b_priv, base)
                    self.assertEqual(
                        a_pub.hex(),
                        "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a",
                    )
                    self.assertEqual(
                        b_pub.hex(),
                        "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f",
                    )
                    shared = "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
                    self.assertEqual(x25519(a_priv, b_pub).hex(), shared)
                    self.assertEqual(x25519(b_priv, a_pub).hex(), shared)

                    # Low-order and non-canonical points (must produce all zeros).
                    low_order = (
                        0,
                        1,
                        325606250916557431795983626356110631294008115727848805560023387167927233504,
                        39382357235489614581723060781553021112529911719440698176882885853963445705823,
                        PRIME - 1,
                        PRIME,
                        PRIME + 1,
                        (1 << 255) + 0,
                        (1 << 255) + 1,
                        (1 << 255) + PRIME - 1,
                        (1 << 255) + PRIME,
                        (1 << 255) + PRIME + 1,
                    )
                    for pt in low_order:
                        self.assertEqual(x25519(a_priv, pt.to_bytes(32, "little")), b"\x00" * 32, pt)

                    # Bit-255 clearing and non-canonical u = 9 + p equivalence.
                    self.assertEqual(x25519(a_priv, (9 + (1 << 255)).to_bytes(32, "little")), a_pub)
                    self.assertEqual(x25519(a_priv, (9 + PRIME).to_bytes(32, "little")), a_pub)

                    # 20 randomized Diffie-Hellman commutativity checks.
                    rng = random.Random(20261229)
                    for _ in range(20):
                        sa = rng.randbytes(32)
                        sb = rng.randbytes(32)
                        self.assertEqual(x25519(sa, x25519(sb, base)), x25519(sb, x25519(sa, base)))

    def test_tampered_implementation_is_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong_a24_constant", "unroll i in 0..10 { r[i] := 121665 *% f[i] }", "unroll i in 0..10 { r[i] := 121666 *% f[i] }"),
            ("drop_scalar_clamp", "k[0] := u8(u64(s[0]) & 248)", "k[0] := s[0]"),
            ("break_cswap_mask", "let mask = 0 -% bit\n    for i in 0..20", "let mask = bit\n    for i in 0..20"),
        )
        for label, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"x25519_bad_{label}_") as d:
                bad_src = Path(d) / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(Path(d) / "bad.o"),
                        fn_name="x25519", target="x86_64", verifier="rust",
                    )


if __name__ == "__main__":
    unittest.main()
