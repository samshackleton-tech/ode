#!/usr/bin/env python3
"""RFC 8439 Poly1305 MAC verified on x86-64 and AArch64.

    python3 examples/poly1305/test_poly1305.py

Packs and verifies `poly1305_mac` on both targets with both verifiers
(`odeverify` and `ode-verify2`), checks that tampered binaries and sources
are refused, and on Linux links the verified object and runs it against the
RFC 8439 Section 2.5.2 test vector and randomized inputs across empty,
partial, exact-block, and multi-block lengths.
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

SOURCE = HERE / "poly1305.ode"
CONTRACT_ID = "ihhpdcbmj5w53sta6y7pidbz6rtsfjp4s3xp2tj5eyzkzubwloqa"

# RFC 8439 Section 2.5.2 test vector.
RFC8439_KEY = bytes.fromhex(
    "85d6be7857556d337f4452fe42d506a8"
    "0103808afb0db2fd4abff6af4149f51b"
)
RFC8439_MSG = b"Cryptographic Forum Research Group"
RFC8439_TAG = bytes.fromhex("a8061dc1305136c6c22b8baf0c0127a9")


def poly1305_ref(key: bytes, msg: bytes) -> bytes:
    """Pure integer RFC 8439 Section 2.5 Poly1305 reference."""
    assert len(key) == 32
    r = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    s = int.from_bytes(key[16:], "little")
    p = (1 << 130) - 5
    acc = 0
    for i in range(0, len(msg), 16):
        blk = msg[i : i + 16]
        n = int.from_bytes(blk + b"\x01", "little")
        acc = ((acc + n) * r) % p
    return ((acc + s) % (1 << 128)).to_bytes(16, "little")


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


class Poly1305Tests(unittest.TestCase):
    def test_pack_audit_and_tamper(self):
        self.assertEqual(poly1305_ref(RFC8439_KEY, RFC8439_MSG), RFC8439_TAG)
        with TemporaryDirectory() as tmp:
            ids = {}
            objs = {}
            for target in ("x86_64", "arm64"):
                obj = Path(tmp) / f"poly1305_{target}.o"
                res = ode_audit.pack_verified(
                    str(SOURCE), str(obj), fn_name="poly1305_mac",
                    target=target, c_abi=True, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", target)
                for name, v in res["verifiers"].items():
                    self.assertTrue(v["ok"], (target, name, v))
                ids[target] = res["contract_b32"]
                objs[target] = obj

            self.assertEqual(ids["x86_64"], ids["arm64"])
            if CONTRACT_ID:
                self.assertEqual(ids["x86_64"], CONTRACT_ID)

            # Single-byte .text tampering must be refused by both verifiers.
            raw = bytearray(objs["x86_64"].read_bytes())
            t_off, t_sz = _text_offset(raw)
            raw[t_off + t_sz // 2] ^= 0x01
            bad = ode_audit.audit(bytes(raw), ids["x86_64"], verifier="both")
            self.assertNotEqual(bad["verdict"], "shown")
            for name, v in bad["verifiers"].items():
                self.assertFalse(v["ok"], (name, v))

            # Native C-ABI execution on Linux (x86_64 or arm64).
            arch_map = {"x86_64": "x86_64", "amd64": "x86_64", "aarch64": "arm64", "arm64": "arm64"}
            native = arch_map.get(platform.machine().lower())
            if sys.platform == "linux" and native in objs:
                so = Path(tmp) / "libpoly1305.so"
                subprocess.run(
                    ["cc", "-shared", "-Wl,-z,noexecstack", str(objs[native]), "-o", str(so)],
                    check=True,
                )
                lib = ctypes.CDLL(str(so))
                fn = getattr(lib, f"accord_{ids[native]}")
                fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
                fn.restype = None

                def run_mac(key: bytes, msg: bytes) -> bytes:
                    out = (ctypes.c_uint8 * 16)()
                    kbuf = (ctypes.c_uint8 * 32).from_buffer_copy(key)
                    mbuf = (ctypes.c_uint8 * max(len(msg), 1))()
                    if msg:
                        ctypes.memmove(mbuf, msg, len(msg))
                    fn(out, kbuf, mbuf, len(msg))
                    return bytes(out)

                self.assertEqual(run_mac(RFC8439_KEY, RFC8439_MSG), RFC8439_TAG)
                self.assertEqual(run_mac(b"\xff" * 32, b"\xff" * 48), poly1305_ref(b"\xff" * 32, b"\xff" * 48))
                self.assertEqual(run_mac(b"\x00" * 32, b""), poly1305_ref(b"\x00" * 32, b""))

                rng = random.Random(20261228)
                for n in (0, 1, 2, 7, 15, 16, 17, 31, 32, 33, 47, 48, 49, 64, 127, 256, 513):
                    key = rng.randbytes(32)
                    msg = rng.randbytes(n)
                    self.assertEqual(run_mac(key, msg), poly1305_ref(key, msg), f"len={n}")

    def test_tampered_source_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong r clamp mask", "& 0x03ffff03", "& 0x03ffffff"),
            ("wrong hibit", "do_step(h, r, tail, 16777216)", "do_step(h, r, tail, 0)"),
            ("wrong reduction constant", "let g0a = h0 + 5", "let g0a = h0 + 6"),
        )
        with TemporaryDirectory() as tmp:
            for label, old, new in mutations:
                self.assertIn(old, src, label)
                mut = Path(tmp) / "mut.ode"
                mut.write_text(src.replace(old, new, 1))
                with self.assertRaises(ode_audit.PackProofError, msg=label):
                    ode_audit.pack_verified(
                        str(mut), str(Path(tmp) / "mut.o"),
                        fn_name="poly1305_mac", target="x86_64",
                        c_abi=True, verifier="both",
                    )


if __name__ == "__main__":
    unittest.main()
