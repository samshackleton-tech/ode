#!/usr/bin/env python3
"""Constant-time, table-free NIST SP 800-38D AES-128-GCM verified on x86-64 and AArch64.

    python3 examples/aes128_gcm/test_aes128_gcm.py

Composes variable-length `aes128_gcm_seal` and constant-time `aes128_gcm_open`
(with branchless shift-register GF(2^128) GHASH, zero lookup tables) by
contract hash with `examples/aes128/aes128.ode`:

  1. Bob proves `aes128_gcm_seal` and `aes128_gcm_open` inside an isolated
     directory holding only `aes128_gcm.ode`, `aes128_spec.ode`, and the
     52-char Accord contract of `aes128_encrypt` (`ydccbxtn...acc`), with no
     AES-128 implementation present (`verdict == "conditional"`).
  2. Alice independently compiles and proves `aes128_encrypt`.
  3. `accord link` joins Bob's object and Alice's object with no re-proving, and
     Carol audits each self-contained 70-function library with both standalone
     verifiers (`accord-verify-lean` and `accord-verify-rust`), checking single-byte `.text`
     tampering and cryptographic source mutations are refused.
  4. On Linux, both linked libraries run natively against official NIST SP
     800-38D Test Cases 1–4 (empty/empty, 16 B, 64 B, and 60 B partial PT +
     20 B partial AAD), single-bit forgery mutations (confirming `False` and
     all-zero plaintext output), and 30 randomized variable-length roundtrips
     cross-checked against an independent pure-Python NIST SP 800-38D reference.
"""
import ctypes
from pathlib import Path
import platform
import random
import shutil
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

AES_SRC = ROOT / "examples/aes128/aes128.ode"
AES_CID = "ydccbxtnmzooaixndrr7f4jvvxu3wxb4lmjzf6lxdpdon2vnc2sq"
SEAL_CID = "frm45wielamwy6yy4d6rytwsyq3muvroqjou37hveai66fqsqmra"
OPEN_CID = "vwnqawimbnuehwgy4itrvxwbficdl7ied3hxqcmq7mqaxnjhbgjq"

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
        nk = [0] * 16
        nk[0] = rk[0] ^ _SBOX[rk[13]] ^ _RCON[rnd]
        nk[1] = rk[1] ^ _SBOX[rk[14]]
        nk[2] = rk[2] ^ _SBOX[rk[15]]
        nk[3] = rk[3] ^ _SBOX[rk[12]]
        for i in range(4, 16):
            nk[i] = rk[i] ^ nk[i - 4]
        rk = nk
        st = [st[i] ^ rk[i] for i in range(16)]
    return bytes(st)


def _ref_ghash_mul(x_b, h_b):
    x = int.from_bytes(x_b, "big")
    v = int.from_bytes(h_b, "big")
    z = 0
    for i in range(128):
        if (x >> (127 - i)) & 1:
            z ^= v
        lsb = v & 1
        v >>= 1
        if lsb:
            v ^= 0xE1 << 120
    return z.to_bytes(16, "big")


def _ref_ghash_feed(y, h, data):
    for i in range(0, len(data), 16):
        blk = data[i : i + 16].ljust(16, b"\x00")
        y = _ref_ghash_mul(bytes(y[j] ^ blk[j] for j in range(16)), h)
    return y


def _ref_gcm_seal(key, iv, aad, pt):
    h = _ref_aes128(key, b"\x00" * 16)
    s0 = _ref_aes128(key, iv + b"\x00\x00\x00\x01")
    ct = bytearray(len(pt))
    for i in range(0, len(pt), 16):
        ks = _ref_aes128(key, iv + (2 + i // 16).to_bytes(4, "big"))
        for j in range(min(16, len(pt) - i)):
            ct[i + j] = pt[i + j] ^ ks[j]
    y = _ref_ghash_feed(_ref_ghash_feed(b"\x00" * 16, h, aad), h, bytes(ct))
    len_blk = (len(aad) * 8).to_bytes(8, "big") + (len(pt) * 8).to_bytes(8, "big")
    y = _ref_ghash_mul(bytes(y[j] ^ len_blk[j] for j in range(16)), h)
    tag = bytes(y[j] ^ s0[j] for j in range(16))
    return bytes(ct) + tag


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


class Aes128GcmTests(unittest.TestCase):
    def test_composed_both_targets_and_nist_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"aes128_gcm_{arch}_") as d:
                dp = Path(d)
                bob = dp / "bob"
                bob.mkdir()
                for name in ("aes128_gcm.ode", "aes128_spec.ode", f"{AES_CID}.acc"):
                    shutil.copy2(HERE / name, bob / name)

                seal_o = dp / "seal.o"
                r_seal = ode_audit.pack_verified(
                    str(bob / "aes128_gcm.ode"), str(seal_o),
                    fn_name="aes128_gcm_seal", target=arch, verifier="both", stores=[str(bob)],
                )
                self.assertEqual(r_seal["verdict"], "conditional", r_seal)
                self.assertEqual(r_seal["contract_b32"], SEAL_CID)
                self.assertEqual(r_seal["obligations"]["trace"], "a3.len, a4")
                self.assertTrue(all(v["ok"] for v in r_seal["verifiers"].values()), r_seal)

                open_o = dp / "open.o"
                r_open = ode_audit.pack_verified(
                    str(bob / "aes128_gcm.ode"), str(open_o),
                    fn_name="aes128_gcm_open", target=arch, verifier="both", stores=[str(bob)],
                )
                self.assertEqual(r_open["verdict"], "conditional", r_open)
                self.assertEqual(r_open["contract_b32"], OPEN_CID)
                self.assertEqual(r_open["obligations"]["trace"], "a3.len, a4")
                self.assertTrue(all(v["ok"] for v in r_open["verifiers"].values()), r_open)

                # Alice independently compiles and proves AES-128.
                aes_o = dp / "aes128.o"
                r_aes = ode_audit.pack_verified(
                    str(AES_SRC), str(aes_o),
                    fn_name="aes128_encrypt", target=arch, verifier="both",
                )
                self.assertEqual(r_aes["verdict"], "shown", r_aes)
                self.assertEqual(r_aes["contract_b32"], AES_CID)

                linked_paths = {}
                for label, bo, cid in (("seal", seal_o, SEAL_CID), ("open", open_o, OPEN_CID)):
                    linked = dp / f"linked_{label}.o"
                    ode_link.join([bo.read_bytes(), aes_o.read_bytes()], str(linked))
                    linked_bytes = linked.read_bytes()
                    au = ode_audit.audit(linked_bytes, cid, verifier="both")
                    self.assertEqual(au["verdict"], "shown", au)
                    self.assertTrue(ode_audit.holds(au), au)
                    self.assertTrue(all(v["ok"] for v in au["verifiers"].values()), au)

                    # Single-byte .text tampering must be refused by both verifiers.
                    bad = bytearray(linked_bytes)
                    bad[_text_offset(bad)] ^= 0x01
                    bad_au = ode_audit.audit(bytes(bad), cid, verifier="both")
                    self.assertFalse(ode_audit.holds(bad_au), bad_au)
                    linked_paths[label] = linked

                if arch == native_arch:
                    seal_so = dp / "seal.so"
                    open_so = dp / "open.so"
                    subprocess.run(["cc", "-shared", "-o", str(seal_so), str(linked_paths["seal"])], check=True)
                    subprocess.run(["cc", "-shared", "-o", str(open_so), str(linked_paths["open"])], check=True)
                    ls = ctypes.CDLL(str(seal_so))
                    lo = ctypes.CDLL(str(open_so))
                    f_seal = getattr(ls, f"accord_{SEAL_CID}")
                    f_open = getattr(lo, f"accord_{OPEN_CID}")
                    f_seal.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
                    f_seal.restype = None
                    f_open.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
                    f_open.restype = ctypes.c_uint8

                    def call_seal(k, iv, aad, pt):
                        pkt = (ctypes.c_uint8 * 256)(*([0xEE] * 256))
                        kb = (ctypes.c_uint8 * 16)(*k)
                        ivb = (ctypes.c_uint8 * 12)(*iv)
                        ap = aad + pt
                        apb = (ctypes.c_uint8 * max(1, len(ap)))(*ap)
                        f_seal(pkt, kb, ivb, apb, len(ap), len(aad))
                        self.assertEqual(bytes(pkt[len(pt) + 16 :]), b"\x00" * (256 - len(pt) - 16))
                        return bytes(pkt[: len(pt) + 16])

                    def call_open(k, iv, aad, pkt):
                        pt_len = len(pkt) - 16
                        out = (ctypes.c_uint8 * 256)(*([0xAA] * 256))
                        kb = (ctypes.c_uint8 * 16)(*k)
                        ivb = (ctypes.c_uint8 * 12)(*iv)
                        ap = aad + pkt
                        apb = (ctypes.c_uint8 * len(ap))(*ap)
                        ok = bool(f_open(out, kb, ivb, apb, len(ap), len(aad)))
                        self.assertEqual(bytes(out[pt_len:]), b"\x00" * (256 - pt_len))
                        return ok, bytes(out[:pt_len])

                    # Official NIST SP 800-38D / McGrew-Viega Test Cases 1-4 (96-bit IVs).
                    cases = (
                        ("00" * 16, "00" * 12, "", "", "", "58e2fccefa7e3061367f1d57a4e7455a"),
                        (
                            "00" * 16,
                            "00" * 12,
                            "",
                            "00" * 16,
                            "0388dace60b6a392f328c2b971b2fe78",
                            "ab6e47d42cec13bdf53a67b21257bddf",
                        ),
                        (
                            "feffe9928665731c6d6a8f9467308308",
                            "cafebabefacedbaddecaf888",
                            "",
                            "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255",
                            "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985",
                            "4d5c2af327cd64a62cf35abd2ba6fab4",
                        ),
                        (
                            "feffe9928665731c6d6a8f9467308308",
                            "cafebabefacedbaddecaf888",
                            "feedfacedeadbeeffeedfacedeadbeefabaddad2",
                            "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
                            "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
                            "5bc94fbc3221a5db94fae95ae7121a47",
                        ),
                    )
                    for idx, (kh, ivh, aadh, pth, cth, th) in enumerate(cases, 1):
                        k, iv, aad, pt = map(bytes.fromhex, (kh, ivh, aadh, pth))
                        got = call_seal(k, iv, aad, pt)
                        self.assertEqual(got.hex(), cth + th, f"TC{idx} seal")
                        ok, dec = call_open(k, iv, aad, got)
                        self.assertTrue(ok, f"TC{idx} open")
                        self.assertEqual(dec, pt, f"TC{idx} pt")

                        # Single-bit forgery in tag, ciphertext, AAD, or IV must return False and zero pt.
                        bad_tag = bytearray(got)
                        bad_tag[-1] ^= 0x01
                        ok2, dec2 = call_open(k, iv, aad, bytes(bad_tag))
                        self.assertFalse(ok2)
                        self.assertEqual(dec2, b"\x00" * len(pt))

                        if len(pt) > 0:
                            bad_ct = bytearray(got)
                            bad_ct[0] ^= 0x80
                            ok3, dec3 = call_open(k, iv, aad, bytes(bad_ct))
                            self.assertFalse(ok3)
                            self.assertEqual(dec3, b"\x00" * len(pt))

                        if len(aad) > 0:
                            bad_aad = bytearray(aad)
                            bad_aad[0] ^= 0x01
                            ok4, dec4 = call_open(k, iv, bytes(bad_aad), got)
                            self.assertFalse(ok4)
                            self.assertEqual(dec4, b"\x00" * len(pt))

                        bad_iv = bytearray(iv)
                        bad_iv[0] ^= 0x01
                        ok5, dec5 = call_open(k, bytes(bad_iv), aad, got)
                        self.assertFalse(ok5)
                        self.assertEqual(dec5, b"\x00" * len(pt))

                    # 30 randomized variable-length roundtrips vs independent NIST SP 800-38D reference.
                    rng = random.Random(20261229)
                    for _ in range(30):
                        k = rng.randbytes(16)
                        iv = rng.randbytes(12)
                        aad = rng.randbytes(rng.randint(0, 80))
                        pt = rng.randbytes(rng.randint(0, 240))
                        got = call_seal(k, iv, aad, pt)
                        self.assertEqual(got, _ref_gcm_seal(k, iv, aad, pt))
                        ok, dec = call_open(k, iv, aad, got)
                        self.assertTrue(ok)
                        self.assertEqual(dec, pt)

    def test_tampered_implementation_is_refused(self):
        src = (HERE / "aes128_gcm.ode").read_text()
        mutations = (
            ("wrong_ghash_poly", "aes128_gcm_seal", "select(lsb == 1, 0xe100000000000000, 0)", "select(lsb == 1, 0xe200000000000000, 0)"),
            ("wrong_j0_counter", "aes128_gcm_seal", "make_ctr_block(out j0, iv, 1)", "make_ctr_block(out j0, iv, 2)"),
            ("drop_forgery_zeroing", "aes128_gcm_open", "pt[rel + j] := u8(select(diff == 0, u64(raw), 0))", "pt[rel + j] := raw"),
        )
        for label, fn_name, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"gcm_bad_{label}_") as d:
                dp = Path(d)
                for f in ("aes128_spec.ode", f"{AES_CID}.acc"):
                    shutil.copy2(HERE / f, dp / f)
                bad_src = dp / "bad.ode"
                bad_src.write_text(src.replace(old, new, 1))
                with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                    ode_audit.pack_verified(
                        str(bad_src), str(dp / "bad.o"),
                        fn_name=fn_name, target="x86_64", verifier="rust", stores=[str(dp)],
                    )


if __name__ == "__main__":
    unittest.main()
