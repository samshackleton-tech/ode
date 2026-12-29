#!/usr/bin/env python3
"""RFC 5869 HKDF-SHA256 composed across three independent layers by contract hash.

    python3 examples/hkdf_sha256/test_hkdf_sha256.py

Demonstrates three-layer independent composition on both x86-64 and AArch64:
1. Bob compiles and proves `hkdf_extract`, `hkdf_sha256`, and
   `hkdf_expand_label32` against only the HMAC-SHA256 contract hash
   (`5tsznpj7vtlyynchlwkvloo2qq6k56mmak74dicyoiygkv7eavbq`), before either
   the HMAC-SHA256 or SHA-256 object exists.
2. Middle Alice independently compiles and proves `hmac_sha256` against only
   the SHA-256 compression contract hash
   (`y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q`).
3. Leaf Alice independently compiles and proves `sha256_compress` from
   `examples/sha256/sha256.ode`.
4. `ode_link.join` composes all three objects with no re-proving into one
   self-contained proof-carrying object verified `shown` by both
   `accord-verify-lean` (Lean 4) and `accord-verify-rust` (Rust) with zero remaining
   requirements.
5. Checks `ode check`, single-byte `.text` tampering, and wrong-algorithm
   source mutations, and on Linux links the three-layer composed objects and
   runs all three RFC 5869 Appendix A test vectors plus randomized length
   grids against Python's `hmac` + `hashlib.sha256`.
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

SOURCE = HERE / "hkdf_sha256.ode"
HMAC_SOURCE = ROOT / "examples" / "hmac_sha256" / "hmac_sha256.ode"
SHA256_SOURCE = ROOT / "examples" / "sha256" / "sha256.ode"

HMAC_ID = "5tsznpj7vtlyynchlwkvloo2qq6k56mmak74dicyoiygkv7eavbq"
SHA256_ID = "y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q"
EXTRACT_ID = "wbp6shsdvbqt7v5wmysaytajbtduaakkghywwwki67d5qnhbicja"
HKDF_ID = "4n7akyaiwonzop2flnlcapz3nwqvrzq6l66bqxmph56dxfwn2eeq"
EXPAND32_ID = "4yjodphumhkdv7ytdkv2fng4h72vbthqg4i373nd7itrhpuac4vq"

# Official RFC 5869 Appendix A.1, A.2, A.3 HKDF-SHA256 test vectors.
RFC5869_VECTORS = (
    (
        "Case 1 (basic)",
        bytes.fromhex("0b" * 22),
        bytes.fromhex("000102030405060708090a0b0c"),
        bytes.fromhex("f0f1f2f3f4f5f6f7f8f9"),
        "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5",
        "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf"
        "34007208d5b887185865",
    ),
    (
        "Case 2 (longer inputs/outputs)",
        bytes(range(0x00, 0x50)),
        bytes(range(0x60, 0xB0)),
        bytes(range(0xB0, 0x100)),
        "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244",
        "b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c"
        "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71"
        "cc30c58179ec3e87c14c01d5c1f3434f1d87",
    ),
    (
        "Case 3 (zero-length salt/info)",
        bytes.fromhex("0b" * 22),
        b"",
        b"",
        "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04",
        "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d"
        "9d201395faa4b61a96c8",
    ),
)


def _ref_hkdf_extract(salt: bytes, ikm: bytes) -> bytes:
    return hmac.new(salt if salt else bytes(32), ikm, hashlib.sha256).digest()


def _ref_hkdf_expand(prk: bytes, info: bytes, length: int) -> bytes:
    t, out = b"", bytearray()
    c = 1
    while len(out) < length:
        t = hmac.new(prk, t + info + bytes([c]), hashlib.sha256).digest()
        out.extend(t)
        c += 1
    return bytes(out[:length])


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


def _load_so(obj_path: Path, sym: str, argtypes, tmp: Path):
    so = tmp / f"lib_{obj_path.stem}.so"
    subprocess.run(
        ["cc", "-shared", "-Wl,-z,noexecstack", str(obj_path), "-o", str(so)],
        check=True,
    )
    lib = ctypes.CDLL(str(so))
    fn = getattr(lib, sym)
    fn.argtypes = argtypes
    fn.restype = None
    return lib, fn


class HkdfSha256Tests(unittest.TestCase):
    def test_three_layer_composition_and_rfc5869_vectors(self):
        with TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            acc_file = HERE / f"{HMAC_ID}.acc"
            self.assertEqual(ode_canon.blake3_b32(acc_file.read_bytes()), HMAC_ID)

            composed = {}
            hmac_objs = {}
            sha_objs = {}
            entries = (
                ("hkdf_extract", EXTRACT_ID),
                ("hkdf_sha256", HKDF_ID),
                ("hkdf_expand_label32", EXPAND32_ID),
            )
            for target in ("x86_64", "arm64"):
                # Layer 1 (Bob): proves HKDF against only the HMAC-SHA256 contract hash.
                bobs = {}
                for fn_name, cid in entries:
                    bob = tmp / f"{fn_name}_{target}.o"
                    rb = ode_audit.pack_verified(
                        str(SOURCE), str(bob), fn_name=fn_name,
                        target=target, verifier="both",
                    )
                    self.assertEqual(rb["contract_b32"], cid, (fn_name, target))
                    self.assertEqual(rb["requires"], [HMAC_ID], (fn_name, target))
                    bobs[fn_name] = bob

                # Layer 2 (middle Alice): proves HMAC-SHA256 against only SHA-256 contract hash.
                hmac_o = tmp / f"hmac_{target}.o"
                rm = ode_audit.pack_verified(
                    str(HMAC_SOURCE), str(hmac_o), fn_name="hmac_sha256",
                    target=target, verifier="both",
                )
                self.assertEqual(rm["contract_b32"], HMAC_ID)
                self.assertEqual(rm["requires"], [SHA256_ID])
                hmac_objs[target] = hmac_o

                # Layer 3 (leaf Alice): proves SHA-256 block compression standalone.
                sha_o = tmp / f"sha256_{target}.o"
                rs = ode_audit.pack_verified(
                    str(SHA256_SOURCE), str(sha_o), fn_name="sha256_compress",
                    target=target, verifier="both",
                )
                self.assertEqual(rs["verdict"], "shown")
                self.assertEqual(rs["contract_b32"], SHA256_ID)
                sha_objs[target] = sha_o

                # Carol composes all three layers with zero re-proving; both verifiers audit `shown`.
                for fn_name, cid in entries:
                    full = tmp / f"{fn_name}_full_{target}.o"
                    j = ode_link.join(
                        [bobs[fn_name].read_bytes(), hmac_o.read_bytes(), sha_o.read_bytes()],
                        str(full), verifier="both",
                    )
                    self.assertEqual(j["verdict"], "shown", (fn_name, target, j))
                    self.assertEqual(j["contract_b32"], cid)
                    for name, v in j["verifiers"].items():
                        self.assertTrue(v["ok"], (fn_name, target, name, v))
                    composed[(fn_name, target)] = full

            # `ode check` must also accept `hkdf_sha256.ode` on both ISAs (canonical comparison parity).
            for target in ("x86_64", "arm64"):
                r = subprocess.run(
                    [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check",
                     str(SOURCE), "--fn", "hkdf_sha256", "--target", target, "--verifier", "both"],
                    capture_output=True, text=True,
                )
                self.assertEqual(r.returncode, 0, (target, r.stdout, r.stderr))

            # Flipping a single byte of machine code in the 3-layer composed object must be refused.
            raw = bytearray(composed[("hkdf_sha256", "x86_64")].read_bytes())
            t_off, t_sz = _text_offset(raw)
            raw[t_off + t_sz // 2] ^= 0x01
            bad = ode_audit.audit(bytes(raw), HKDF_ID, verifier="both")
            self.assertNotEqual(bad["verdict"], "shown")
            for name, v in bad["verifiers"].items():
                self.assertFalse(v["ok"], (name, v))

            # Native Linux C-ABI execution against RFC 5869 Appendix A + randomized grids.
            arch_map = {"x86_64": "x86_64", "amd64": "x86_64", "aarch64": "arm64", "arm64": "arm64"}
            native = arch_map.get(platform.machine().lower())
            if sys.platform == "linux" and ("hkdf_sha256", native) in composed:
                slice_args = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]
                _l1, fn_ext = _load_so(composed[("hkdf_extract", native)], f"accord_{EXTRACT_ID}", slice_args, tmp)
                _l2, fn_hkdf = _load_so(composed[("hkdf_sha256", native)], f"accord_{HKDF_ID}", slice_args, tmp)
                _l3, fn_exp32 = _load_so(
                    composed[("hkdf_expand_label32", native)], f"accord_{EXPAND32_ID}",
                    [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p], tmp,
                )

                def run_slice(fn, out_len, a: bytes, b: bytes) -> bytes:
                    out = (ctypes.c_uint8 * out_len)()
                    abuf = (ctypes.c_uint8 * max(len(a), 1))()
                    if a:
                        ctypes.memmove(abuf, a, len(a))
                    bbuf = (ctypes.c_uint8 * max(len(b), 1))()
                    if b:
                        ctypes.memmove(bbuf, b, len(b))
                    fn(out, abuf, len(a), bbuf, len(b))
                    return bytes(out)

                # All 3 RFC 5869 Appendix A test vectors: Extract PRK + Case 3 full OKM.
                for label, ikm, salt, info, exp_prk, exp_okm in RFC5869_VECTORS:
                    got_prk = run_slice(fn_ext, 32, salt, ikm).hex()
                    self.assertEqual(got_prk, exp_prk, f"RFC 5869 {label} PRK")
                    self.assertEqual(got_prk, _ref_hkdf_extract(salt, ikm).hex())
                    if not info:
                        got_okm = run_slice(fn_hkdf, 64, salt, ikm)[: len(exp_okm) // 2].hex()
                        self.assertEqual(got_okm, exp_okm, f"RFC 5869 {label} OKM")
                    else:
                        # Also verify RFC 5869 Cases 1 (10-byte info) and 2 (80-byte info)
                        # natively through 3-layer linked `hkdf_expand` instantiated for `len(info)`.
                        n = len(info)
                        inst = SOURCE.read_text()
                        for old, new in (
                            ("spec fn hkdf_msg1_32(info: [32]u8) -> [33]u8 {\n    [if j < 32 { info[j] } else { 1 } for j in 0..33]",
                             f"spec fn hkdf_msg1_32(info: [{n}]u8) -> [{n + 1}]u8 {{\n    [if j < {n} {{ info[j] }} else {{ 1 }} for j in 0..{n + 1}]"),
                            ("spec fn hkdf_msg_next_32(prev: [32]u8, info: [32]u8, c: u8) -> [65]u8 {\n    [if j < 32 { prev[j] } else if j < 64 { info[j - 32] } else { c } for j in 0..65]",
                             f"spec fn hkdf_msg_next_32(prev: [32]u8, info: [{n}]u8, c: u8) -> [{32 + n + 1}]u8 {{\n    [if j < 32 {{ prev[j] }} else if j < {32 + n} {{ info[j - 32] }} else {{ c }} for j in 0..{32 + n + 1}]"),
                            ("spec fn hkdf_expand_label32_spec(prk: [32]u8, info: [32]u8) -> [96]u8",
                             f"spec fn hkdf_expand_label32_spec(prk: [32]u8, info: [{n}]u8) -> [96]u8"),
                            ("fn do_msg1_32(out m: [33]u8, info: [32]u8)\n    ensures m == hkdf_msg1_32(info)\n{\n    for i in 0..32\n        invariant m[0..i] == hkdf_msg1_32(info)[0..i]\n    {\n        m[i] := info[i]\n    }\n    m[32] := 1",
                             f"fn do_msg1_32(out m: [{n + 1}]u8, info: [{n}]u8)\n    ensures m == hkdf_msg1_32(info)\n{{\n    for i in 0..{n}\n        invariant m[0..i] == hkdf_msg1_32(info)[0..i]\n    {{\n        m[i] := info[i]\n    }}\n    m[{n}] := 1"),
                            ("fn do_msg_next_32(out m: [65]u8, prev: [32]u8, info: [32]u8, c: u8)\n    ensures m == hkdf_msg_next_32(prev, info, c)\n{\n    for i in 0..32\n        invariant m[0..i] == hkdf_msg_next_32(prev, info, c)[0..i]\n    {\n        m[i] := prev[i]\n    }\n    for i in 0..32\n        invariant m[0..32] == hkdf_msg_next_32(prev, info, c)[0..32],\n                  m[32..32 + i] == hkdf_msg_next_32(prev, info, c)[32..32 + i]\n    {\n        m[32 + i] := info[i]\n    }\n    m[64] := c",
                             f"fn do_msg_next_32(out m: [{32 + n + 1}]u8, prev: [32]u8, info: [{n}]u8, c: u8)\n    ensures m == hkdf_msg_next_32(prev, info, c)\n{{\n    for i in 0..32\n        invariant m[0..i] == hkdf_msg_next_32(prev, info, c)[0..i]\n    {{\n        m[i] := prev[i]\n    }}\n    for i in 0..{n}\n        invariant m[0..32] == hkdf_msg_next_32(prev, info, c)[0..32],\n                  m[32..32 + i] == hkdf_msg_next_32(prev, info, c)[32..32 + i]\n    {{\n        m[32 + i] := info[i]\n    }}\n    m[{32 + n}] := c"),
                            ("    prk: [32]u8,\n    info: [32]u8,\n)", f"    prk: [32]u8,\n    info: [{n}]u8,\n)"),
                            ("    var m1: [33]u8 align(8)\n    var m2: [65]u8 align(8)", f"    var m1: [{n + 1}]u8 align(8)\n    var m2: [{32 + n + 1}]u8 align(8)"),
                            ("    ensures okm == hkdf_expand_label32_spec(prk, info)\n    stack(1024)",
                             f"    ensures okm == hkdf_expand_label32_spec(prk, info)\n    stack({max(1024, 1024 + ((2 * n + 63) // 64) * 64)})"),
                        ):
                            self.assertIn(old, inst, label)
                            inst = inst.replace(old, new, 1)
                        inst_path = tmp / f"hkdf_info{n}.ode"
                        inst_path.write_text(inst)
                        inst_o = tmp / f"hkdf_info{n}.o"
                        ri = ode_audit.pack_verified(
                            str(inst_path), str(inst_o), fn_name="hkdf_expand_label32",
                            target=native, verifier="both", stores=[str(HERE)],
                        )
                        full_i = tmp / f"hkdf_info{n}_full.o"
                        ji = ode_link.join(
                            [inst_o.read_bytes(), hmac_objs[native].read_bytes(), sha_objs[native].read_bytes()],
                            str(full_i), verifier="both",
                        )
                        self.assertEqual(ji["verdict"], "shown", (label, ji))
                        _li, fn_i = _load_so(
                            full_i, f"accord_{ri['contract_b32']}",
                            [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p], tmp,
                        )
                        out_i = (ctypes.c_uint8 * 96)()
                        prk_b = bytes.fromhex(exp_prk)
                        fn_i(out_i, (ctypes.c_uint8 * 32)(*prk_b), (ctypes.c_uint8 * n)(*info))
                        self.assertEqual(bytes(out_i)[: len(exp_okm) // 2].hex(), exp_okm, f"RFC 5869 {label} OKM")

                # Randomized salt/IKM length grid for Extract and one-shot HKDF-SHA256.
                rng = random.Random(20261229)
                for sl in (0, 1, 13, 32, 64, 65, 80, 131):
                    for il in (0, 1, 22, 55, 64, 80, 131):
                        salt, ikm = rng.randbytes(sl), rng.randbytes(il)
                        prk = _ref_hkdf_extract(salt, ikm)
                        self.assertEqual(run_slice(fn_ext, 32, salt, ikm), prk, (sl, il))
                        self.assertEqual(run_slice(fn_hkdf, 64, salt, ikm), _ref_hkdf_expand(prk, b"", 64), (sl, il))

                # Randomized 3-block 96-byte `hkdf_expand_label32`.
                for _ in range(16):
                    prk, info = rng.randbytes(32), rng.randbytes(32)
                    out96 = (ctypes.c_uint8 * 96)()
                    fn_exp32(out96, (ctypes.c_uint8 * 32)(*prk), (ctypes.c_uint8 * 32)(*info))
                    self.assertEqual(bytes(out96), _ref_hkdf_expand(prk, info, 96))

    def test_tampered_source_refused(self):
        src = SOURCE.read_text()
        mutations = (
            ("wrong first counter byte", "m[0] := 1", "m[0] := 2"),
            ("wrong second counter byte", "m[32] := 2", "m[32] := 3"),
            ("wrong zero-salt fill", "unroll i in 0..32 { z[i] := 0 }", "unroll i in 0..32 { z[i] := 1 }"),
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
                        fn_name="hkdf_sha256", target="x86_64", verifier="both", stores=[str(HERE)],
                    )


if __name__ == "__main__":
    unittest.main()
