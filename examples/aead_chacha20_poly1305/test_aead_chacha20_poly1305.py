#!/usr/bin/env python3
"""RFC 8439 Section 2.8 ChaCha20-Poly1305 AEAD composed from two suppliers by contract hash.

    python3 examples/aead_chacha20_poly1305/test_aead_chacha20_poly1305.py

Demonstrates two-supplier composition on both x86-64 and AArch64:
1. Bob compiles and proves `aead_seal` and constant-time `aead_open` against
   only the ChaCha20 (`cz3g7ut5erqzkfdccljirggx7olo64u5odguv5jhtl6qygjsbmiq`)
   and Poly1305 (`bbmkkmukifszdak65dl743ydsg3a33cja7fa34frtx2uqhmzrmwa`)
   contract hashes, before either supplier compiles or delivers code.
2. Supplier 1 independently proves `chacha20_block` from
   `examples/chacha20/chacha20.ode`, and Supplier 2 independently proves
   `poly1305_mac` from `examples/poly1305/poly1305.ode`.
3. `ode_link.join` composes all three objects with no re-proving into one
   self-contained proof-carrying object verified `shown` by both
   `accord-verify-lean` (Lean 4) and `accord-verify-rust` (Rust) with zero remaining
   requirements.
4. Checks single-byte `.text` tampering and wrong-algorithm source mutations,
   and on Linux links the composed objects and checks the official RFC 8439
   Section 2.8.2 test vector, forgery rejection (zeroed plaintext on any AAD,
   ciphertext, or tag tamper), and 32 randomized seal/open roundtrips.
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
import ode_canon
import ode_link

SOURCE = HERE / "aead_chacha20_poly1305.ode"
CHACHA20_SOURCE = ROOT / "examples" / "chacha20" / "chacha20.ode"
POLY1305_SOURCE = ROOT / "examples" / "poly1305" / "poly1305.ode"

CHACHA20_ID = "cz3g7ut5erqzkfdccljirggx7olo64u5odguv5jhtl6qygjsbmiq"
POLY1305_ID = "bbmkkmukifszdak65dl743ydsg3a33cja7fa34frtx2uqhmzrmwa"
SEAL_ID = "3kra455ba6snzx5yafkhpv5evocgsugu2qukpgn5y7eueoa7fuia"
OPEN_ID = "enfiwciikgirancnoaalnic2ysnvkwh2qnknigcv6zftgvxe6b7a"

# Official RFC 8439 Section 2.8.2 AEAD_CHACHA20_POLY1305 test vector.
RFC8439_KEY = bytes.fromhex(
    "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
)
RFC8439_NONCE = bytes.fromhex("070000004041424344454647")
RFC8439_AAD = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
RFC8439_PT = (
    b"Ladies and Gentlemen of the class of '99: "
    b"If I could offer you only one tip for the future, "
    b"sunscreen would be it."
)
RFC8439_CT = bytes.fromhex(
    "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
    "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
    "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
    "3ff4def08e4b7a9de576d26586cec64b6116"
)
RFC8439_TAG = bytes.fromhex("1ae10b594f09e26a7e902ecbd0600691")


def _rotl32(v, n):
    return ((v << n) | (v >> (32 - n))) & 0xFFFFFFFF


def _ref_chacha20_block(key: bytes, counter: int, nonce: bytes) -> bytes:
    st = list(struct.unpack("<4I8II3I", b"expand 32-byte k" + key + struct.pack("<I", counter) + nonce))
    x = list(st)
    for _ in range(10):
        for a, b, c, d in (
            (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
            (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
        ):
            x[a] = (x[a] + x[b]) & 0xFFFFFFFF; x[d] = _rotl32(x[d] ^ x[a], 16)
            x[c] = (x[c] + x[d]) & 0xFFFFFFFF; x[b] = _rotl32(x[b] ^ x[c], 12)
            x[a] = (x[a] + x[b]) & 0xFFFFFFFF; x[d] = _rotl32(x[d] ^ x[a], 8)
            x[c] = (x[c] + x[d]) & 0xFFFFFFFF; x[b] = _rotl32(x[b] ^ x[c], 7)
    return struct.pack("<16I", *(((x[i] + st[i]) & 0xFFFFFFFF) for i in range(16)))


def _ref_poly1305(key: bytes, msg: bytes) -> bytes:
    r = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    s = int.from_bytes(key[16:], "little")
    p = (1 << 130) - 5
    acc = 0
    for off in range(0, len(msg), 16):
        blk = msg[off : off + 16]
        n = int.from_bytes(blk + b"\x01", "little")
        acc = ((acc + n) * r) % p
    return ((acc + s) % (1 << 128)).to_bytes(16, "little")


def _ref_aead_seal(key: bytes, nonce: bytes, aad: bytes, pt: bytes) -> bytes:
    otk = _ref_chacha20_block(key, 0, nonce)[:32]
    ks = _ref_chacha20_block(key, 1, nonce) + _ref_chacha20_block(key, 2, nonce)
    ct = bytes(a ^ b for a, b in zip(pt, ks))
    pad = lambda b: b"\x00" * ((-len(b)) % 16)
    mac_data = aad + pad(aad) + ct + pad(ct) + struct.pack("<QQ", len(aad), len(ct))
    return ct + _ref_poly1305(otk, mac_data)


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


def _load_so(obj_path: Path, sym: str, argtypes, restype, tmp: Path):
    so = tmp / f"lib_{obj_path.stem}.so"
    subprocess.run(
        ["cc", "-shared", "-Wl,-z,noexecstack", str(obj_path), "-o", str(so)],
        check=True,
    )
    lib = ctypes.CDLL(str(so))
    fn = getattr(lib, sym)
    fn.argtypes = argtypes
    fn.restype = restype
    return lib, fn


class AeadChaCha20Poly1305Tests(unittest.TestCase):
    def test_two_supplier_composition_and_rfc8439_vectors(self):
        with TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for cid in (CHACHA20_ID, POLY1305_ID):
                acc_file = HERE / f"{cid}.acc"
                self.assertEqual(ode_canon.blake3_b32(acc_file.read_bytes()), cid)

            composed = {}
            entries = (("aead_seal", SEAL_ID), ("aead_open", OPEN_ID))
            for target in ("x86_64", "arm64"):
                # Bob proves AEAD against only the ChaCha20 + Poly1305 contract hashes.
                bobs = {}
                for fn_name, cid in entries:
                    bob = tmp / f"{fn_name}_{target}.o"
                    rb = ode_audit.pack_verified(
                        str(SOURCE), str(bob), fn_name=fn_name,
                        target=target, verifier="both",
                    )
                    self.assertEqual(rb["contract_b32"], cid, (fn_name, target))
                    self.assertEqual(sorted(rb["requires"]), sorted([CHACHA20_ID, POLY1305_ID]), (fn_name, target))
                    bobs[fn_name] = bob

                # Two independent suppliers deliver ChaCha20 and Poly1305 objects.
                ch_o = tmp / f"chacha20_{target}.o"
                rc = ode_audit.pack_verified(
                    str(CHACHA20_SOURCE), str(ch_o), fn_name="chacha20_block",
                    target=target, verifier="both",
                )
                self.assertEqual(rc["verdict"], "shown")
                self.assertEqual(rc["contract_b32"], CHACHA20_ID)

                po_o = tmp / f"poly1305_{target}.o"
                rp = ode_audit.pack_verified(
                    str(POLY1305_SOURCE), str(po_o), fn_name="poly1305_mac",
                    target=target, verifier="both",
                )
                self.assertEqual(rp["verdict"], "shown")
                self.assertEqual(rp["contract_b32"], POLY1305_ID)

                # Carol composes Bob + ChaCha20 + Poly1305 with zero re-proving.
                for fn_name, cid in entries:
                    full = tmp / f"{fn_name}_full_{target}.o"
                    j = ode_link.join(
                        [bobs[fn_name].read_bytes(), ch_o.read_bytes(), po_o.read_bytes()],
                        str(full), verifier="both",
                    )
                    self.assertEqual(j["verdict"], "shown", (fn_name, target, j))
                    self.assertEqual(j["contract_b32"], cid)
                    for name, v in j["verifiers"].items():
                        self.assertTrue(v["ok"], (fn_name, target, name, v))
                    composed[(fn_name, target)] = full

            # Flipping a single byte of machine code in the composed object must be refused.
            raw = bytearray(composed[("aead_seal", "x86_64")].read_bytes())
            t_off, t_sz = _text_offset(raw)
            raw[t_off + t_sz // 2] ^= 0x01
            bad = ode_audit.audit(bytes(raw), SEAL_ID, verifier="both")
            self.assertNotEqual(bad["verdict"], "shown")
            for name, v in bad["verifiers"].items():
                self.assertFalse(v["ok"], (name, v))

            # Native Linux C-ABI execution against RFC 8439 Section 2.8.2 + forgery + roundtrips.
            arch_map = {"x86_64": "x86_64", "amd64": "x86_64", "aarch64": "arm64", "arm64": "arm64"}
            native = arch_map.get(platform.machine().lower())
            if sys.platform == "linux" and ("aead_seal", native) in composed:
                _ls, fn_seal = _load_so(
                    composed[("aead_seal", native)], f"accord_{SEAL_ID}",
                    [ctypes.c_void_p] * 5, None, tmp,
                )
                _lo, fn_open = _load_so(
                    composed[("aead_open", native)], f"accord_{OPEN_ID}",
                    [ctypes.c_void_p] * 5, ctypes.c_uint8, tmp,
                )

                def run_seal(key: bytes, nonce: bytes, aad: bytes, pt: bytes) -> bytes:
                    out = (ctypes.c_uint8 * 130)()
                    kw = (ctypes.c_uint32 * 8)(*struct.unpack("<8I", key))
                    nw = (ctypes.c_uint32 * 3)(*struct.unpack("<3I", nonce))
                    fn_seal(out, kw, nw, (ctypes.c_uint8 * 12)(*aad), (ctypes.c_uint8 * 114)(*pt))
                    return bytes(out)

                def run_open(key: bytes, nonce: bytes, aad: bytes, pkt: bytes):
                    out = (ctypes.c_uint8 * 114)(*([0xAA] * 114))
                    kw = (ctypes.c_uint32 * 8)(*struct.unpack("<8I", key))
                    nw = (ctypes.c_uint32 * 3)(*struct.unpack("<3I", nonce))
                    ok = fn_open(out, kw, nw, (ctypes.c_uint8 * 12)(*aad), (ctypes.c_uint8 * 130)(*pkt))
                    return bool(ok), bytes(out)

                # Official RFC 8439 Section 2.8.2 test vector.
                pkt = run_seal(RFC8439_KEY, RFC8439_NONCE, RFC8439_AAD, RFC8439_PT)
                self.assertEqual(pkt[:114], RFC8439_CT)
                self.assertEqual(pkt[114:], RFC8439_TAG)
                self.assertEqual(pkt, _ref_aead_seal(RFC8439_KEY, RFC8439_NONCE, RFC8439_AAD, RFC8439_PT))

                ok, got_pt = run_open(RFC8439_KEY, RFC8439_NONCE, RFC8439_AAD, pkt)
                self.assertTrue(ok)
                self.assertEqual(got_pt, RFC8439_PT)

                # Forgery checks: flipping any byte in AAD, ciphertext, or tag returns False + zeroed pt.
                for idx in (0, 11):
                    bad_aad = bytearray(RFC8439_AAD)
                    bad_aad[idx] ^= 0x01
                    ok, got_pt = run_open(RFC8439_KEY, RFC8439_NONCE, bytes(bad_aad), pkt)
                    self.assertFalse(ok)
                    self.assertEqual(got_pt, bytes(114))
                for idx in (0, 63, 113, 114, 129):
                    bad_pkt = bytearray(pkt)
                    bad_pkt[idx] ^= 0x80
                    ok, got_pt = run_open(RFC8439_KEY, RFC8439_NONCE, RFC8439_AAD, bytes(bad_pkt))
                    self.assertFalse(ok)
                    self.assertEqual(got_pt, bytes(114))

                # 32 randomized seal/open roundtrips checked against independent RFC 8439 reference.
                rng = random.Random(20261229)
                for _ in range(32):
                    key, nonce, aad, pt = rng.randbytes(32), rng.randbytes(12), rng.randbytes(12), rng.randbytes(114)
                    got_pkt = run_seal(key, nonce, aad, pt)
                    self.assertEqual(got_pkt, _ref_aead_seal(key, nonce, aad, pt))
                    ok, dec = run_open(key, nonce, aad, got_pkt)
                    self.assertTrue(ok)
                    self.assertEqual(dec, pt)

    def test_tampered_source_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong counter for block 1", "do_ks(out ks1, key, 1, nonce)", "do_ks(out ks1, key, 2, nonce)"),
            ("wrong AAD length in mac_data", "m[144] := 12", "m[144] := 13"),
            ("wrong ciphertext length in mac_data", "m[152] := 114", "m[152] := 113"),
        )
        with TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for label, old, new in mutations:
                self.assertIn(old, src, label)
                mut = tmp / "mut.ode"
                mut.write_text(src.replace(old, new, 1))
                with self.assertRaises(ode_audit.PackProofError, msg=label):
                    ode_audit.pack_verified(
                        str(mut), str(tmp / "mut.o"),
                        fn_name="aead_seal", target="x86_64", verifier="both", stores=[str(HERE)],
                    )


if __name__ == "__main__":
    unittest.main()
