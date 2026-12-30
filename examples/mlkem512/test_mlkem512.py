#!/usr/bin/env python3
"""ML-KEM-512 (FIPS 203), proved for x86-64 and AArch64 and compared with OpenSSL.

    python3 examples/mlkem512/test_mlkem512.py

  1. The maker of the three operations proves them in a directory that has the contract of
     `keccak_f1600`, named by its hash, and no implementation of it (`conditional`).
  2. The maker of Keccak proves `examples/sha3/keccak_f1600.ode`.
  3. `accord link` joins the two, with no proof made again, and both verifiers show each linked
     file (`shown`). A file with one bit of its code changed is refused, and so is a source
     with a mistake in the arithmetic, the rounding or the implicit rejection.
  4. The table of the contract is that of appendix A of FIPS 203, worked out here.
  5. On Linux or an Apple M series the linked code gives what OpenSSL 4.1.1 gives, on fixed vectors, also for a
     ciphertext that was changed.
"""
import ctypes
import hashlib
from pathlib import Path
import shutil
import struct
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "examples"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import native
import ode_audit
import ode_link

KECCAK_SRC = ROOT / "examples/sha3/keccak_f1600.ode"
KECCAK_CID = "nrhn2y7x4wsvwkjspolehoetb2ugssmjt7q5zaqfvpavi7ropvhq"
KEYGEN_CID = "5yppioyeiwfkkkwllkkldz6v44x6zku7qycs3724dka7vbdpn6xa"
ENCAPS_CID = "6wo5tq27hr47bisvi4sc27f6lmhtauyjk2hhnipqafnzbvjzqkta"
DECAPS_CID = "6mf4urn4azzhl3i7otmnfndzwhqdublmgijxkzufsdfpv7ptthca"

# Deterministic FIPS 203 ML-KEM-512 vectors certified against OpenSSL 4.1.1
# (`openssl genpkey -algorithm ML-KEM-512 -pkeyopt hexseed:<d><z>` and
# `openssl pkeyutl -encap -pkeyopt hexikme:<m>` / `-decap`).
OPENSSL_KATS = (
    (
        "00" * 32,
        "11" * 32,
        "22" * 32,
        "52b46f0597ac5cb10c6281ad5731f18d599feaa92ce24d897d4084195b27e448",
        "d32b14611a36ff61378b5472833e86761eb8510304215ca2db8dc804d577c049",
        "8b8115dc762bbef341216d506fb6629dcd5f39d4864b5c4f78b49a5f72181e82",
        "4055bfdb9ac0dc23af199ca3447f20d004ae5bd659cb2e1b81dac01195e2120c",
        "5d09ef9afa1b3fc2486b6b193c95cc353fd8f39205c6482b098e21d2606ce743",
    ),
    (
        bytes(range(32)).hex(),
        bytes(range(32, 64)).hex(),
        bytes(range(64, 96)).hex(),
        "3ae268dccc5456ac0d0f9b39257dc48fe081383b97c400512d712b739762daee",
        "17fb29b8c4baf74fb81eea15ffd583b3e37f5a5b8dcf6db96c72c3b3751d6f17",
        "81efe667826848514dcae46fc10cfd34f7b95ed6900e094f727c9e7cccc34df2",
        "14cace3e48771b316676afad2cfcfe8488daaa4fad954e57236caa3f24a42cf7",
        "32ee1fb3f7bd2915218e9c1b2d0d2da88f0edce6804278bab3a6123c5bb64fc4",
    ),
    (
        hashlib.sha256(b"fips203-d").hexdigest(),
        hashlib.sha256(b"fips203-z").hexdigest(),
        hashlib.sha256(b"fips203-m").hexdigest(),
        "0bb3695825ac6504d0888e5ecdb4ff47254b93efff830048f677714954183f68",
        "b43f6e7c46131fecc928e54fdb3ce5177e5feb5f36af0ee0a4e4d96325ae770a",
        "2f32093e8b6dc160e46e30bfc0a4d9138bbf33e318593ee5364a63c7e8e57676",
        "07b13194e172d907d308ce031b707e45d829fc3eb7e2cbf03540f841b3f2d591",
        "efba1f2eb4dc7c5ba41829aa02f6c69a57dc28de2c61e10d0d984489f43c22f7",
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


class Mlkem512Tests(unittest.TestCase):
    def test_composed_both_targets_and_fips203_vectors(self):
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), TemporaryDirectory(prefix=f"mlkem512_{arch}_") as d:
                dp = Path(d)
                bob = dp / "bob"
                bob.mkdir()
                for name in ("mlkem512.ode", "keccak_spec.ode", f"{KECCAK_CID}.acc"):
                    shutil.copy2(HERE / name, bob / name)

                k_o = dp / "keccak.o"
                r_k = ode_audit.pack_verified(
                    str(KECCAK_SRC), str(k_o),
                    fn_name="keccak_f1600", target=arch, verifier="both",
                )
                self.assertEqual(r_k["verdict"], "shown", r_k)
                self.assertEqual(r_k["contract_b32"], KECCAK_CID)

                linked_paths = {}
                for fn_name, cid, shows in (
                    ("mlkem512_keygen", KEYGEN_CID, None),          # rho, by the definition that gives it
                    ("mlkem512_encaps", ENCAPS_CID, "a1"),          # the public key
                    ("mlkem512_decaps", DECAPS_CID, "a1[1536..1568]"),  # rho, in the public key in the private one
                ):
                    bo = dp / f"{fn_name}.o"
                    r = ode_audit.pack_verified(
                        str(bob / "mlkem512.ode"), str(bo),
                        fn_name=fn_name, target=arch, verifier="both", stores=[str(bob)],
                    )
                    self.assertEqual(r["verdict"], "conditional", r)
                    self.assertEqual(r["contract_b32"], cid)
                    trace = r["obligations"]["trace"]
                    if shows is None:
                        self.assertEqual(r["glossary"][trace.split("(")[0]], "rho_spec")
                        self.assertEqual(trace.split("(")[1], "a1)")
                    else:
                        self.assertEqual(trace, shows)
                    self.assertTrue(all(v["ok"] for v in r["verifiers"].values()), r)

                    linked = dp / f"linked_{fn_name}.o"
                    ode_link.join([bo.read_bytes(), k_o.read_bytes()], str(linked))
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

                if arch == native.MACHINE:
                    f_kg = native.function(linked_paths["mlkem512_keygen"], KEYGEN_CID)
                    f_kg.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
                    f_kg.restype = None
                    f_en = native.function(linked_paths["mlkem512_encaps"], ENCAPS_CID)
                    f_en.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
                    f_en.restype = None
                    f_de = native.function(linked_paths["mlkem512_decaps"], DECAPS_CID)
                    f_de.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
                    f_de.restype = None

                    def run_kg(d_seed, z_seed):
                        out = (ctypes.c_uint8 * 2432)()
                        f_kg(out, (ctypes.c_uint8 * 32)(*d_seed), (ctypes.c_uint8 * 32)(*z_seed))
                        raw = bytes(out)
                        return raw[:800], raw[800:]

                    def run_en(ek, m):
                        out = (ctypes.c_uint8 * 800)()
                        f_en(out, (ctypes.c_uint8 * 800)(*ek), (ctypes.c_uint8 * 32)(*m))
                        raw = bytes(out)
                        return raw[:768], raw[768:]

                    def run_de(dk, ct):
                        out = (ctypes.c_uint8 * 32)()
                        f_de(out, (ctypes.c_uint8 * 1632)(*dk), (ctypes.c_uint8 * 768)(*ct))
                        return bytes(out)

                    for dh, zh, mh, ekh, dkh, cth, ssh, sst in OPENSSL_KATS:
                        ek, dk = run_kg(bytes.fromhex(dh), bytes.fromhex(zh))
                        self.assertEqual(hashlib.sha256(ek).hexdigest(), ekh)
                        self.assertEqual(hashlib.sha256(dk).hexdigest(), dkh)
                        ct, ss = run_en(ek, bytes.fromhex(mh))
                        self.assertEqual(hashlib.sha256(ct).hexdigest(), cth)
                        self.assertEqual(ss.hex(), ssh)
                        self.assertEqual(run_de(dk, ct), ss)
                        ct_bad = bytearray(ct)
                        ct_bad[0] ^= 1
                        self.assertEqual(run_de(dk, bytes(ct_bad)).hex(), sst)

                    for r in range(5):
                        d_seed = hashlib.sha256(f"d{r}".encode()).digest()
                        z_seed = hashlib.sha256(f"z{r}".encode()).digest()
                        m = hashlib.sha256(f"m{r}".encode()).digest()
                        ek, dk = run_kg(d_seed, z_seed)
                        ct, ss = run_en(ek, m)
                        self.assertEqual(run_de(dk, ct), ss)
                        ct_bad = bytearray(ct)
                        ct_bad[(r * 137) % 768] ^= 0x80
                        self.assertEqual(
                            run_de(dk, bytes(ct_bad)),
                            hashlib.shake_256(z_seed + bytes(ct_bad)).digest(32),
                        )

    def test_the_table_is_that_of_appendix_a(self):
        src = (HERE / "mlkem512.ode").read_text()
        table = src.split("spec fn zetas() -> [128]u16 {")[1].split("[", 1)[1].split("]")[0]
        bit_rev7 = [int(f"{i:07b}"[::-1], 2) for i in range(128)]
        self.assertEqual([int(z) for z in table.split(",") if z.strip()], [pow(17, r, 3329) for r in bit_rev7])
        # The product of two polynomials is taken modulo X^2 - 17^(2 BitRev7(k) + 1), written there as zs[64 + k // 2] or its negative.
        for k in range(128):
            z = pow(17, bit_rev7[64 + k // 2], 3329)
            self.assertEqual(pow(17, 2 * bit_rev7[k] + 1, 3329), z if k % 2 == 0 else 3329 - z)

    def test_tampered_implementation_is_refused(self):
        src = (HERE / "mlkem512.ode").read_text()
        mutations = (
            ("drop_barrett_sub", "mlkem512_keygen",
             "return u16(select(r >= 3329, r -% 3329, r))", "return u16(r)"),
            ("wrong_zeta", "mlkem512_keygen", "zs[1] := 1729", "zs[1] := 1728"),
            ("wrong_compress10", "mlkem512_encaps",
             "return ((n + 1664) * 82570715) >> 38",
             "return ((n + 1664) * 82570714) >> 38"),
            ("drop_implicit_reject", "mlkem512_decaps",
             "csel32(out ss, k_p, k_bar, ok)", "csel32(out ss, k_p, k_p, ok)"),
        )
        for label, fn_name, old, new in mutations:
            self.assertIn(old, src, label)
            with self.subTest(label=label), TemporaryDirectory(prefix=f"mlkem_bad_{label}_") as d:
                dp = Path(d)
                for f in ("keccak_spec.ode", f"{KECCAK_CID}.acc"):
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
