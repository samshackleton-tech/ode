#!/usr/bin/env python3
"""Constant-time 8-object hybrid public-key encryption verified on x86-64 and AArch64.

    python3 examples/sealed_box/test_sealed_box.py

Composes X25519 (RFC 7748), HKDF-SHA256 (RFC 5869 -> HMAC-SHA256 -> SHA-256),
and ChaCha20-Poly1305 AEAD (RFC 8439 -> ChaCha20 + Poly1305) purely by Accord
contract hashes across four composition layers:

  1. Bob proves `seal_box` and `open_box` inside an isolated directory holding
     only `sealed_box.ode`, `crypto_specs.ode`, and the four supplier `.acc`
     contracts (no supplier implementation files present), with `trace = nothing`.
  2. Seven independent suppliers compile and prove their own objects (`x25519`,
     `sha256_compress`, `hmac_sha256`, `hkdf_sha256`, `chacha20_block`,
     `poly1305_mac`, `aead_seal`, `aead_open`).
  3. `accord link` joins all eight objects into one self-contained library per
     operation with no re-proving, and Carol audits each complete 98-function /
     101-function binary with both standalone verifiers (`accord-verify-lean` and
     `accord-verify-rust`) and checks single-byte `.text` tamper refusal.
  4. On Linux, the linked libraries run natively end-to-end against RFC 7748
     §6.1 keys cross-checked with an independent Python RFC 7748 + RFC 5869 +
     RFC 8439 reference, five single-bit forgery mutations (confirming `False`
     and all-zero plaintext output), and five randomized sender/receiver pairs.
"""
import ctypes
import hashlib
import hmac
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

SEAL_CID = "jmq6eimfxlk5lrjygz4l4wosq4ynmhwrg7cbkbpt5nf27vmkutqa"
OPEN_CID = "i3wpg65o6u4lpvl6c5b4i4obq6xaosprwzlv7u7ptj6zdwllpz5q"
X25519_CID = "2z6xtvfer4rdt2zfwupuiwvmoyrb4privjf6totz7jkg2zk4w3pq"

ACC_FILES = (
    "2z6xtvfer4rdt2zfwupuiwvmoyrb4privjf6totz7jkg2zk4w3pq.acc",
    "4n7akyaiwonzop2flnlcapz3nwqvrzq6l66bqxmph56dxfwn2eeq.acc",
    "lncily47bjpkrk5eytzp35ophmnqggahwgtnqq4n2of7o4oa7ala.acc",
    "dqstezllhr5tlx7nj6fzswfaegsaim6bhnlottbjhdzq4fkogo5a.acc",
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


def _rotl32(v, n):
    return ((v << n) | (v >> (32 - n))) & 0xFFFFFFFF


def _chacha20_block_ref(key_b, counter, nonce_b):
    st = list(struct.unpack("<4I8II3I", b"expand 32-byte k" + key_b + struct.pack("<I", counter) + nonce_b))
    w = list(st)
    for _ in range(10):
        for a, b, c, d in (
            (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
            (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
        ):
            w[a] = (w[a] + w[b]) & 0xFFFFFFFF; w[d] = _rotl32(w[d] ^ w[a], 16)
            w[c] = (w[c] + w[d]) & 0xFFFFFFFF; w[b] = _rotl32(w[b] ^ w[c], 12)
            w[a] = (w[a] + w[b]) & 0xFFFFFFFF; w[d] = _rotl32(w[d] ^ w[a], 8)
            w[c] = (w[c] + w[d]) & 0xFFFFFFFF; w[b] = _rotl32(w[b] ^ w[c], 7)
    return struct.pack("<16I", *(((w[i] + st[i]) & 0xFFFFFFFF) for i in range(16)))


def _poly1305_ref(key32, msg):
    r = int.from_bytes(key32[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    s = int.from_bytes(key32[16:], "little")
    p = (1 << 130) - 5
    acc = 0
    for i in range(0, len(msg), 16):
        blk = msg[i : i + 16]
        acc = ((acc + int.from_bytes(blk + b"\x01", "little")) * r) % p
    return ((acc + s) % (1 << 128)).to_bytes(16, "little")


def _aead_seal_ref(key32, nonce12, aad, pt):
    otk = _chacha20_block_ref(key32, 0, nonce12)[:32]
    ks = _chacha20_block_ref(key32, 1, nonce12) + _chacha20_block_ref(key32, 2, nonce12)
    ct = bytes(pt[i] ^ ks[i] for i in range(len(pt)))
    pad_aad = b"\x00" * ((16 - len(aad) % 16) % 16)
    pad_ct = b"\x00" * ((16 - len(ct) % 16) % 16)
    mac_data = aad + pad_aad + ct + pad_ct + struct.pack("<QQ", len(aad), len(ct))
    return ct + _poly1305_ref(otk, mac_data)


def _hkdf_sha256_64_ref(salt, ikm):
    prk = hmac.new(salt, ikm, hashlib.sha256).digest()
    t1 = hmac.new(prk, b"\x01", hashlib.sha256).digest()
    t2 = hmac.new(prk, t1 + b"\x02", hashlib.sha256).digest()
    return t1 + t2


class SealedBoxCompositionTests(unittest.TestCase):
    def test_bob_before_alice_8_object_link_and_native_end_to_end(self):
        native_arch = (
            "x86_64" if platform.system() == "Linux" and platform.machine() == "x86_64"
            else "arm64" if platform.system() == "Linux" and platform.machine() == "aarch64"
            else None
        )
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"sealed_box_{arch}_") as d:
                td = Path(d)
                # Phase 1: Bob proves seal_box & open_box in isolation (only .acc contracts, no supplier code).
                bob_dir = td / "bob"
                bob_dir.mkdir()
                for name in ("sealed_box.ode", "crypto_specs.ode", *ACC_FILES):
                    shutil.copy2(HERE / name, bob_dir / name)
                bob_src = bob_dir / "sealed_box.ode"
                bob_seal_o = bob_dir / "seal_box.o"
                bob_open_o = bob_dir / "open_box.o"

                r_seal = ode_audit.pack_verified(
                    str(bob_src), str(bob_seal_o), fn_name="seal_box", target=arch, verifier="both"
                )
                self.assertEqual(r_seal["verdict"], "conditional", r_seal)
                self.assertEqual(r_seal["contract_b32"], SEAL_CID)
                self.assertEqual(r_seal["obligations"]["trace"], "nothing")
                self.assertTrue(all(v["ok"] for v in r_seal["verifiers"].values()), r_seal)

                r_open = ode_audit.pack_verified(
                    str(bob_src), str(bob_open_o), fn_name="open_box", target=arch, verifier="both"
                )
                self.assertEqual(r_open["verdict"], "conditional", r_open)
                self.assertEqual(r_open["contract_b32"], OPEN_CID)
                self.assertEqual(r_open["obligations"]["trace"], "nothing")
                self.assertTrue(all(v["ok"] for v in r_open["verifiers"].values()), r_open)

                # Phase 2: Seven independent suppliers build their objects.
                sup_dir = td / "suppliers"
                sup_dir.mkdir()
                specs = (
                    ("x25519", ROOT / "examples/x25519/x25519.ode", "x25519"),
                    ("sha256", ROOT / "examples/sha256/sha256.ode", "sha256_compress"),
                    ("hmac", ROOT / "examples/hmac_sha256/hmac_sha256.ode", "hmac_sha256"),
                    ("hkdf", ROOT / "examples/hkdf_sha256/hkdf_sha256.ode", "hkdf_sha256"),
                    ("chacha20", ROOT / "examples/chacha20/chacha20.ode", "chacha20_block"),
                    ("poly1305", ROOT / "examples/poly1305/poly1305.ode", "poly1305_mac"),
                    ("aead_seal", ROOT / "examples/aead_chacha20_poly1305/aead_chacha20_poly1305.ode", "aead_seal"),
                    ("aead_open", ROOT / "examples/aead_chacha20_poly1305/aead_chacha20_poly1305.ode", "aead_open"),
                )
                objs = {}
                for name, src, fn in specs:
                    p = sup_dir / f"{name}.o"
                    res = ode_audit.pack_verified(str(src), str(p), fn_name=fn, target=arch, verifier="rust")
                    self.assertIn(res["verdict"], ("shown", "conditional"), (name, res))
                    objs[name] = p.read_bytes()

                # Phase 3: Link all 8 objects per operation with no re-proving; Carol audits both on both verifiers.
                seal_linked_p = td / "seal_linked.o"
                open_linked_p = td / "open_linked.o"
                ode_link.join([
                    bob_seal_o.read_bytes(),
                    objs["x25519"],
                    objs["hkdf"], objs["hmac"], objs["sha256"],
                    objs["aead_seal"], objs["chacha20"], objs["poly1305"],
                ], str(seal_linked_p))
                ode_link.join([
                    bob_open_o.read_bytes(),
                    objs["x25519"],
                    objs["hkdf"], objs["hmac"], objs["sha256"],
                    objs["aead_open"], objs["chacha20"], objs["poly1305"],
                ], str(open_linked_p))

                seal_linked = seal_linked_p.read_bytes()
                open_linked = open_linked_p.read_bytes()

                aud_seal = ode_audit.audit(seal_linked, SEAL_CID, verifier="both")
                self.assertEqual(aud_seal["verdict"], "shown", aud_seal)
                self.assertEqual(aud_seal["obligations"]["trace"], "nothing")
                self.assertTrue(all(v["ok"] for v in aud_seal["verifiers"].values()), aud_seal)

                aud_open = ode_audit.audit(open_linked, OPEN_CID, verifier="both")
                self.assertEqual(aud_open["verdict"], "shown", aud_open)
                self.assertEqual(aud_open["obligations"]["trace"], "nothing")
                self.assertTrue(all(v["ok"] for v in aud_open["verifiers"].values()), aud_open)

                # Single-byte .text tamper refusal on the linked binary.
                bad = bytearray(seal_linked)
                bad[_text_offset(bad)] ^= 0x01
                bad_aud = ode_audit.audit(bytes(bad), SEAL_CID, verifier="both")
                self.assertFalse(ode_audit.holds(bad_aud), bad_aud)

                # Phase 4: Native Linux end-to-end execution + RFC reference cross-check + forgery rejection.
                if arch == native_arch:
                    seal_so = td / "seal.so"
                    open_so = td / "open.so"
                    x_so = td / "x25519.so"
                    subprocess.run(["cc", "-shared", "-o", str(seal_so), str(seal_linked_p)], check=True)
                    subprocess.run(["cc", "-shared", "-o", str(open_so), str(open_linked_p)], check=True)
                    subprocess.run(["cc", "-shared", "-o", str(x_so), str(sup_dir / "x25519.o")], check=True)

                    fn_seal = getattr(ctypes.CDLL(str(seal_so)), f"accord_{SEAL_CID}")
                    fn_seal.argtypes = [ctypes.POINTER(ctypes.c_uint8)] * 6
                    fn_seal.restype = None

                    fn_open = getattr(ctypes.CDLL(str(open_so)), f"accord_{OPEN_CID}")
                    fn_open.argtypes = [ctypes.POINTER(ctypes.c_uint8)] * 6
                    fn_open.restype = ctypes.c_bool

                    fn_x = getattr(ctypes.CDLL(str(x_so)), f"accord_{X25519_CID}")
                    fn_x.argtypes = [ctypes.POINTER(ctypes.c_uint8)] * 3
                    fn_x.restype = None

                    def run_x(sk, u):
                        out = (ctypes.c_uint8 * 32)()
                        fn_x(out, (ctypes.c_uint8 * 32)(*sk), (ctypes.c_uint8 * 32)(*u))
                        return bytes(out)

                    def run_seal(eph_sk, peer_pk, salt, aad, pt):
                        pkt = (ctypes.c_uint8 * 130)()
                        fn_seal(
                            pkt,
                            (ctypes.c_uint8 * 32)(*eph_sk),
                            (ctypes.c_uint8 * 32)(*peer_pk),
                            (ctypes.c_uint8 * 32)(*salt),
                            (ctypes.c_uint8 * 12)(*aad),
                            (ctypes.c_uint8 * 114)(*pt),
                        )
                        return bytes(pkt)

                    def run_open(own_sk, eph_pk, salt, aad, pkt):
                        pt = (ctypes.c_uint8 * 114)(*([0xAA] * 114))
                        ok = fn_open(
                            pt,
                            (ctypes.c_uint8 * 32)(*own_sk),
                            (ctypes.c_uint8 * 32)(*eph_pk),
                            (ctypes.c_uint8 * 32)(*salt),
                            (ctypes.c_uint8 * 12)(*aad),
                            (ctypes.c_uint8 * 130)(*pkt),
                        )
                        return ok, bytes(pt)

                    # RFC 7748 §6.1 Alice (sender ephemeral) -> Bob (recipient) keypair + RFC 8439 §2.8.2 plaintext.
                    eph_sk = bytes.fromhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
                    bob_sk = bytes.fromhex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
                    base = bytes([9] + [0] * 31)
                    eph_pk = run_x(eph_sk, base)
                    bob_pk = run_x(bob_sk, base)
                    salt = bytes(range(32))
                    aad = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
                    pt = (
                        b"Ladies and Gentlemen of the class of '99: "
                        b"If I could offer you only one tip for the future, sunscreen would be it."
                    )

                    pkt = run_seal(eph_sk, bob_pk, salt, aad, pt)

                    # Exact match against independent RFC 7748 + RFC 5869 + RFC 8439 reference!
                    shared = bytes.fromhex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")
                    okm = _hkdf_sha256_64_ref(salt, shared)
                    expected_pkt = _aead_seal_ref(okm[:32], okm[32:44], aad, pt)
                    self.assertEqual(pkt, expected_pkt)

                    # Authentic open recovers exact plaintext.
                    self.assertEqual(run_open(bob_sk, eph_pk, salt, aad, pkt), (True, pt))

                    # Five single-bit forgeries -> False + all-zero plaintext.
                    for label, m_eph, m_salt, m_aad, m_pkt in (
                        ("ct", eph_pk, salt, aad, bytes([pkt[0] ^ 1]) + pkt[1:]),
                        ("tag", eph_pk, salt, aad, pkt[:-1] + bytes([pkt[-1] ^ 1])),
                        ("aad", eph_pk, salt, bytes([aad[0] ^ 1]) + aad[1:], pkt),
                        ("salt", eph_pk, bytes([salt[0] ^ 1]) + salt[1:], aad, pkt),
                        ("eph_pk", bytes([eph_pk[0] ^ 1]) + eph_pk[1:], salt, aad, pkt),
                    ):
                        self.assertEqual(run_open(bob_sk, m_eph, m_salt, m_aad, m_pkt), (False, b"\x00" * 114), label)

                    # Five randomized sender/recipient roundtrips.
                    rng = random.Random(20261229)
                    for _ in range(5):
                        s_sk = rng.randbytes(32)
                        r_sk = rng.randbytes(32)
                        s_pk = run_x(s_sk, base)
                        r_pk = run_x(r_sk, base)
                        s_salt = rng.randbytes(32)
                        s_aad = rng.randbytes(12)
                        s_pt = rng.randbytes(114)
                        c_pkt = run_seal(s_sk, r_pk, s_salt, s_aad, s_pt)
                        self.assertEqual(run_open(r_sk, s_pk, s_salt, s_aad, c_pkt), (True, s_pt))


if __name__ == "__main__":
    unittest.main()
