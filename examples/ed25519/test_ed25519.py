#!/usr/bin/env python3
"""Constant-time RFC 8032 Ed25519 digital signatures verified on x86-64 and AArch64.

    python3 examples/ed25519/test_ed25519.py

Composes all three standard RFC 8032 Ed25519 operations (`ed25519_pubkey`,
`ed25519_sign`, `ed25519_verify`) purely by Accord contract hash with
`examples/sha512/sha512.ode`:

  1. Bob proves `ed25519_pubkey` (`trace = nothing`), `ed25519_sign`
     (`reveal msg.len`), and `ed25519_verify` (`reveal msg.len`) in an isolated
     directory holding only `ed25519.ode`, `sha512_spec.ode`, and the 52-char
     Accord contract of `sha512_compress` (`pvhc5sj6...acc`), with no SHA-512
     implementation present (`verdict == "conditional"`).
  2. Alice independently compiles and proves `sha512_compress`.
  3. `accord link` joins each of Bob's objects with Alice's `sha512.o` with no
     re-proving, and Carol audits each linked library with both standalone
     verifiers (`accord-verify-lean` and `accord-verify-rust`), checking single-byte `.text`
     tampering and cryptographic source mutations are refused.
  4. On Linux, all three linked libraries run natively against official RFC
     8032 §7.1 vectors (TEST 1 empty, TEST 2 1-byte, TEST 3 2-byte, TEST
     SHA(abc) 64-byte, plus an OpenSSL-verified 1,023-byte 9-block message on
     the TEST 1024 keypair), malleability rejection (`S + L`), non-canonical
     encodings (`y = p`, `x = 0` with sign bit 1, off-curve points), single-bit
     forgeries, and 5 randomized multi-block sign/verify roundtrips.
"""
import ctypes
import hashlib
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

SHA512_SRC = ROOT / "examples/sha512/sha512.ode"
SHA512_CID = "pvhc5sj6jwdwgbsil5v3vpdizn25kbdfmsulgcid3vz55qjliopa"
PUBKEY_CID = "e64iyqvxao5kvd44ux7sdrzn47j7mlwsvq3ucwgqjjfbp3n46lqq"
SIGN_CID = "q7perw6ss4eiwoal4mpozjxg5ubnuj56hmb2tyc3qlkxdz4q6wyq"
VERIFY_CID = "36lwzgpf6zvmubzr3ydmrosti7hu4u3vom7o2vdta6gby7cazgha"

_P = (1 << 255) - 19
_L = (1 << 252) + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _P - 2, _P)) % _P
_D2 = (2 * _D) % _P
_I = pow(2, (_P - 1) // 4, _P)
_BY = (4 * pow(5, _P - 2, _P)) % _P
_U = (_BY * _BY - 1) % _P
_V = (_D * _BY * _BY + 1) % _P
_BX = (_U * pow(_V, 3, _P) * pow((_U * pow(_V, 7, _P)) % _P, (_P - 5) // 8, _P)) % _P
if (_V * _BX * _BX) % _P != _U:
    _BX = (_BX * _I) % _P
if _BX & 1:
    _BX = _P - _BX
_BASE = (_BX, _BY, 1, (_BX * _BY) % _P)


def _ref_add(p1, p2):
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (t1 * _D2 * t2) % _P
    d = (2 * z1 * z2) % _P
    e, f, g, h = (b - a) % _P, (d - c) % _P, (d + c) % _P, (b + a) % _P
    return ((e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P)


def _ref_mul(s, pt):
    r = (0, 1, 1, 0)
    q = pt
    while s:
        if s & 1:
            r = _ref_add(r, q)
        q = _ref_add(q, q)
        s >>= 1
    return r


def _ref_enc(pt):
    zi = pow(pt[2], _P - 2, _P)
    x = (pt[0] * zi) % _P
    y = (pt[1] * zi) % _P
    b = bytearray(y.to_bytes(32, "little"))
    b[31] |= (x & 1) << 7
    return bytes(b)


def _ref_sign(seed, msg):
    h = bytearray(hashlib.sha512(seed).digest())
    h[0] &= 248
    h[31] &= 127
    h[31] |= 64
    a = int.from_bytes(h[:32], "little")
    pk = _ref_enc(_ref_mul(a, _BASE))
    r = int.from_bytes(hashlib.sha512(bytes(h[32:]) + msg).digest(), "little") % _L
    rb = _ref_enc(_ref_mul(r, _BASE))
    k = int.from_bytes(hashlib.sha512(rb + pk + msg).digest(), "little") % _L
    s = (r + k * a) % _L
    return pk, rb + s.to_bytes(32, "little")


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


class Ed25519Tests(unittest.TestCase):
    def test_composed_both_targets_and_rfc8032_vectors(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"ed25519_{arch}_") as d:
                dp = Path(d)
                bob = dp / "bob"
                bob.mkdir()
                for name in ("ed25519.ode", "sha512_spec.ode", f"{SHA512_CID}.acc"):
                    shutil.copy2(HERE / name, bob / name)

                sha_o = dp / "sha512.o"
                r_sha = ode_audit.pack_verified(
                    str(SHA512_SRC), str(sha_o),
                    fn_name="sha512_compress", target=arch, verifier="both",
                )
                self.assertEqual(r_sha["verdict"], "shown", r_sha)
                self.assertEqual(r_sha["contract_b32"], SHA512_CID)

                linked_paths = {}
                specs = (
                    ("ed25519_pubkey", PUBKEY_CID, "nothing"),
                    ("ed25519_sign", SIGN_CID, "a2.len"),
                    ("ed25519_verify", VERIFY_CID, "a1.len"),
                )
                for fn_name, cid, exp_trace in specs:
                    bo = dp / f"{fn_name}.o"
                    r = ode_audit.pack_verified(
                        str(bob / "ed25519.ode"), str(bo),
                        fn_name=fn_name, target=arch, verifier="both", stores=[str(bob)],
                    )
                    self.assertEqual(r["verdict"], "conditional", r)
                    self.assertEqual(r["contract_b32"], cid)
                    self.assertEqual(r["obligations"]["trace"], exp_trace)
                    self.assertTrue(all(v["ok"] for v in r["verifiers"].values()), r)

                    linked = dp / f"linked_{fn_name}.o"
                    ode_link.join([bo.read_bytes(), sha_o.read_bytes()], str(linked))
                    lb = linked.read_bytes()
                    au = ode_audit.audit(lb, cid, verifier="both")
                    self.assertEqual(au["verdict"], "shown", au)
                    self.assertTrue(ode_audit.holds(au), au)
                    self.assertTrue(all(v["ok"] for v in au["verifiers"].values()), au)

                    bad = bytearray(lb)
                    bad[_text_offset(bad)] ^= 0x01
                    bad_au = ode_audit.audit(bytes(bad), cid, verifier="both")
                    self.assertFalse(ode_audit.holds(bad_au), bad_au)
                    linked_paths[fn_name] = linked

                if arch == native_arch:
                    sos = {}
                    for fn_name in ("ed25519_pubkey", "ed25519_sign", "ed25519_verify"):
                        so = dp / f"{fn_name}.so"
                        subprocess.run(["cc", "-shared", "-o", str(so), str(linked_paths[fn_name])], check=True)
                        sos[fn_name] = ctypes.CDLL(str(so))
                    f_pk = getattr(sos["ed25519_pubkey"], f"accord_{PUBKEY_CID}")
                    f_pk.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
                    f_pk.restype = None
                    f_sg = getattr(sos["ed25519_sign"], f"accord_{SIGN_CID}")
                    f_sg.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
                    f_sg.restype = None
                    f_vf = getattr(sos["ed25519_verify"], f"accord_{VERIFY_CID}")
                    f_vf.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p]
                    f_vf.restype = ctypes.c_uint8

                    def call_pk(seed):
                        out = (ctypes.c_uint8 * 32)()
                        f_pk(out, (ctypes.c_uint8 * 32)(*seed))
                        return bytes(out)

                    def call_sign(seed, msg):
                        out = (ctypes.c_uint8 * 64)()
                        mb = (ctypes.c_uint8 * max(1, len(msg)))(*msg)
                        f_sg(out, (ctypes.c_uint8 * 32)(*seed), mb, len(msg))
                        return bytes(out)

                    def call_verify(pk, msg, sig):
                        mb = (ctypes.c_uint8 * max(1, len(msg)))(*msg)
                        return bool(f_vf((ctypes.c_uint8 * 32)(*pk), mb, len(msg), (ctypes.c_uint8 * 64)(*sig)))

                    # Official RFC 8032 Section 7.1 test vectors (TEST 1, 2, 3, SHA(abc))
                    # plus an OpenSSL-verified 1,023-byte 9-block message on the TEST 1024 keypair.
                    vectors = (
                        (
                            "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
                            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
                            b"",
                            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
                        ),
                        (
                            "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
                            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
                            bytes.fromhex("72"),
                            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
                        ),
                        (
                            "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
                            "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
                            bytes.fromhex("af82"),
                            "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
                        ),
                        (
                            "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42",
                            "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
                            bytes.fromhex("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"),
                            "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704",
                        ),
                        (
                            "f5e5767cf153319517630f226876b86c8160cc583bc013744c6bf255f5cc0ee5",
                            "278117fc144c72340f67d0f2316e8386ceffbf2b2428c9c51fef7c597f1d426e",
                            bytes((i * 37 + 11) & 0xFF for i in range(1023)),
                            "21ce03fafbb2032a4609c6cdc48206790fbd9462dd18418e040d4eb690b5011b3fa5548d5382599ff673b0e627c7929465e347a67a5635746dc4250588e00702",
                        ),
                    )
                    for seed_h, pk_h, msg, sig_h in vectors:
                        seed = bytes.fromhex(seed_h)
                        pk_e = bytes.fromhex(pk_h)
                        sig_e = bytes.fromhex(sig_h)
                        self.assertEqual(call_pk(seed), pk_e)
                        sig = call_sign(seed, msg)
                        self.assertEqual(sig, sig_e)
                        self.assertTrue(call_verify(pk_e, msg, sig))
                        for pos in (0, 31, 32, 63):
                            bs = bytearray(sig)
                            bs[pos] ^= 0x01
                            self.assertFalse(call_verify(pk_e, msg, bytes(bs)))
                        bp = bytearray(pk_e)
                        bp[0] ^= 0x01
                        self.assertFalse(call_verify(bytes(bp), msg, sig))
                        self.assertFalse(call_verify(pk_e, msg + b"\x00", sig))
                        s_mal = int.from_bytes(sig[32:], "little") + _L
                        if s_mal < (1 << 256):
                            self.assertFalse(call_verify(pk_e, msg, sig[:32] + s_mal.to_bytes(32, "little")))

                    # Non-canonical y = p, x = 0 with sign bit 1, and off-curve y = 2.
                    sig0 = bytes.fromhex(vectors[0][3])
                    self.assertFalse(call_verify(_P.to_bytes(32, "little"), b"", sig0))
                    self.assertFalse(call_verify(bytes([1] + [0] * 30 + [0x80]), b"", sig0))
                    self.assertFalse(call_verify(bytes([2] + [0] * 31), b"", sig0))

                    # 5 randomized multi-block sign/verify roundtrips across SHA-512 block boundaries.
                    rng = random.Random(20261229)
                    for mlen in (0, 55, 111, 112, 260):
                        seed = rng.randbytes(32)
                        msg = rng.randbytes(mlen)
                        exp_pk, exp_sig = _ref_sign(seed, msg)
                        self.assertEqual(call_pk(seed), exp_pk)
                        got_sig = call_sign(seed, msg)
                        self.assertEqual(got_sig, exp_sig)
                        self.assertTrue(call_verify(exp_pk, msg, got_sig))

    def test_tampered_implementation_is_refused(self):
        src = (HERE / "ed25519.ode").read_text()
        mutations = (
            ("wrong_d2_constant", "ed25519_pubkey", "o[0] := 45281625;", "o[0] := 45281626;"),
            ("drop_clamp", "ed25519_pubkey", "a[0] := u8(u64(h[0]) & 248)", "a[0] := h[0]"),
            ("drop_s_canonical", "ed25519_verify", "return (s_ok & a_ok & r_ok & eq_ok) == 1", "return (a_ok & r_ok & eq_ok) == 1"),
        )
        for label, fn_name, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"ed25519_bad_{label}_") as d:
                dp = Path(d)
                for f in ("sha512_spec.ode", f"{SHA512_CID}.acc"):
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
