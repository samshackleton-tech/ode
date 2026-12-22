#!/usr/bin/env python3
"""Cold dual-ISA test suite for proof-carrying x86-64 decoder & standalone `x86-decode-check`.

Runs with `ODE_PROOF_CACHE=0` and `--verifier both` across BOTH `x86_64` and `arm64`:
1. Cold pack of `x86_decode.ode` (`zbkq7szk...`) & `x86_text_gate.ode` (`fmmkdxyh...`),
   Bob-first conditional audit (`requires=1`, zero Alice code), Carol link (`r3vatnat...`),
   wrong-Alice-library control, 1-byte `.text` tamper controls against BOTH verifiers, and
   cross-ISA link mismatch control.
2. Independent Lean 4 recipient receipt (`x86_decode_receive.py --controls`) anchored directly
   to `x86.tab` — verifying 170/170 negative controls refused (85 per ISA).
3. Live native Linux x86-64 execution:
   - `ctypes` equivalence of `x86_decode_one` vs `core/decode.py` on every way of
     `x86.tab`, every strict prefix truncation, single-byte mutations, 10,000 random
     buffers, and every instruction of `x86-decode-check-x86`, `x86_decode_x86.o`, and
     `x86_text_gate_x86.o`.
   - Live zero-libc `x86-decode-check-x86` self-decoding, 13-byte chunked pipe, full
     `sse41`/`avx`/`avx2`/`avx512`/`sha` policy matrix (`'0'..'9'`), 1..15-byte NOP forms,
     in-bounds `jmp`/`jcc`/`call` branches, 25+ adversarial ELF64 & x86-64 `.text` mutations
     (including non-canonical encodings, truncated tails, OOB rel8/rel32 branches, OOB `call`
     in `ET_EXEC`, illegal `ud2`/`int3`/`hlt`, extra `SHF_EXECINSTR`), exact max stdin, and
     oversized stdin fail-stop exit 1.
"""
from concurrent.futures import ProcessPoolExecutor
import ctypes
import importlib.util
import os
from pathlib import Path
import platform
import random
import struct
import subprocess
import sys
import tempfile
import unittest

os.environ["ODE_PROOF_CACHE"] = "0"

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "kcheck", ROOT / "arm64", ROOT / "core", ROOT / "advice", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import bob_x86_decode_runner


def _decoder_of(tab):
    """`core/decode.py` over the table of this folder: the instructions that the verified decoder knows."""
    os.environ["ODE_TABLE"] = str(tab)
    try:
        spec = importlib.util.spec_from_file_location("x86_decode_of_this_folder", ROOT / "core" / "decode.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        del os.environ["ODE_TABLE"]


x86_decode = _decoder_of(HERE / "x86.tab")
import encode as x86_encode
import ode_audit
import ode_canon
import ode_exec
import ode_link
import x86_decode_receive

ONE_CID = x86_decode_receive.ONE_CID
GATE_CID = "eamhlj4vl5xey6empgjxl5wsxpkql3a4h3a7xduayuy5ipgc5bba"
EXEC_CID = x86_decode_receive.EXEC_CID
MAX_STDIN = 1769472

NEED_CODE = {None: 0, "sse41": 1, "avx": 2, "avx2": 3, "avx512": 4, "sha": 5}

# Exact 6 RIP-relative / call `late` way encodings from `x86.tab`.
LATE_WAY_SAMPLES = {
    50: bytes.fromhex("488d0500000000"),          # lea rax, [rip + 0]
    72: bytes.fromhex("e800000000"),              # call +0
    116: bytes.fromhex("0f280500000000"),         # movaps xmm0, [rip + 0]
    117: bytes.fromhex("c5f8280500000000"),       # vmovaps xmm0, [rip + 0]
    161: bytes.fromhex("62f27d48580500000000"),   # vpbroadcastd zmm0, [rip + 0]
    172: bytes.fromhex("62f17548fe0500000000"),   # vpaddd zmm0, zmm1, [rip + 0]
}


def _pack_one(src_path, out_path, target):
    os.environ["ODE_PROOF_CACHE"] = "0"
    return ode_audit.pack_verified(
        str(src_path), str(out_path), target=target, c_abi=True, verifier="both",
    )


def _sample_way_bytes(idx, way):
    if idx in LATE_WAY_SAMPLES:
        return LATE_WAY_SAMPLES[idx]
    b = dict(way.fixed)
    for _, names in way.fields.items():
        val = None
        for k in names:
            if k in b:
                val = b[k]
                break
        if val is None:
            k0 = names[0]
            if k0 in ("D", "S", "B", "P", "b", "s"):
                val = 1 if k0 in ("S", "s") else 0
            elif k0 in ("X", "Y", "Z"):
                val = {"X": 0, "Y": 1, "Z": 2}[k0]
            elif k0 == "M":
                val = 1
            elif k0 in ("N", "n"):
                val = 0
            elif k0 in ("I", "K"):
                val = 1 if way.imm == "cb" else 0
            else:
                val = 0
        for k in names:
            if isinstance(k, str) and k not in b:
                b[k] = val
    return x86_encode.encode(way, b, 0)


def _build_min_x86_elf(text_bytes, *, e_machine=62, e_type=1, extra_exec=False,
                       dup_text=False, drop_text=False):
    """Build a minimal synthetic x86-64 ELF64 object containing `text_bytes` in `.text`."""
    shstr = bytearray(b"\x00")

    def add_name(s):
        off = len(shstr)
        shstr.extend(s.encode("ascii") + b"\x00")
        return off

    n_shstr = add_name(".shstrtab")
    n_text = add_name(".text")
    n_extra = add_name(".text.extra") if extra_exec else 0

    off_text = 64
    body = bytearray(text_bytes)
    off_extra = off_text + len(body)
    if extra_exec:
        body.extend(b"\xc3")
    off_shstr = off_text + len(body)
    body.extend(shstr)
    while (64 + len(body)) % 8 != 0:
        body.append(0)
    shoff = 64 + len(body)

    shdrs = [
        struct.pack("<IIQQQQIIQQ", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
        struct.pack("<IIQQQQIIQQ", n_shstr, 3, 0, 0, off_shstr, len(shstr), 0, 0, 1, 0),
    ]
    if not drop_text:
        shdrs.append(struct.pack("<IIQQQQIIQQ", n_text, 1, 6, 0, off_text, len(text_bytes), 0, 0, 1, 0))
    if dup_text:
        shdrs.append(struct.pack("<IIQQQQIIQQ", n_text, 1, 6, 0, off_text, len(text_bytes), 0, 0, 1, 0))
    if extra_exec:
        shdrs.append(struct.pack("<IIQQQQIIQQ", n_extra, 1, 6, 0, off_extra, 1, 0, 0, 1, 0))

    e_ident = b"\x7fELF\x02\x01\x01" + b"\x00" * 9
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        e_ident, e_type, e_machine, 1,
        0, 0, shoff, 0,
        64, 0, 0, 64, len(shdrs), 1,
    )
    return ehdr + bytes(body) + b"".join(shdrs)


def _run_exec(bin_path, data, *, chunk_size=None):
    if chunk_size is None:
        r = subprocess.run([str(bin_path)], input=data, capture_output=True)
        return r.returncode, r.stdout, r.stderr
    with subprocess.Popen(
        [str(bin_path)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    ) as p:
        assert p.stdin is not None
        try:
            for i in range(0, len(data), chunk_size):
                p.stdin.write(data[i:i + chunk_size])
                p.stdin.flush()
        except BrokenPipeError:
            pass
        finally:
            try:
                p.stdin.close()
            except OSError:
                pass
        out = p.stdout.read() if p.stdout else b""
        err = p.stderr.read() if p.stderr else b""
        rc = p.wait()
        return rc, out, err


class TestTables(unittest.TestCase):
    def test_every_instruction_here_is_one_of_odes(self):
        """The tables of this folder are the instructions that the two decoders were proved for. Ode's own
        tables may have more; what is here has to mean the same there."""
        sys.path.insert(0, str(ROOT / "core"))
        import table
        for here, ode in ((HERE / "x86.tab", ROOT / "core" / "x86.tab"), (HERE / "arm64.tab", ROOT / "arm64" / "arm64.tab")):
            known = {(r.name, r.asm, r.text, str(r.effect), tuple(r.bytes)) for r in table.read(str(ode))}
            for r in table.read(str(here)):
                self.assertIn((r.name, r.asm, r.text, str(r.effect), tuple(r.bytes)), known)


class TestX86Decode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.TemporaryDirectory(prefix="test_x86_decode_")
        cls.tmp = Path(cls.td.name)

        # Cold pack x86_decode.ode and x86_text_gate.ode for BOTH x86_64 and arm64
        # (ODE_PROOF_CACHE=0, --verifier both) in parallel processes.
        jobs = [
            ("one_x86", HERE / "x86_decode.ode", cls.tmp / "x86_decode_x86.o", "x86_64"),
            ("one_arm", HERE / "x86_decode.ode", cls.tmp / "x86_decode_arm.o", "arm64"),
            ("gate_x86", HERE / "x86_text_gate.ode", cls.tmp / "x86_text_gate_x86.o", "x86_64"),
            ("gate_arm", HERE / "x86_text_gate.ode", cls.tmp / "x86_text_gate_arm.o", "arm64"),
        ]
        cls.pack_res = {}
        cls.paths = {}
        with ProcessPoolExecutor(max_workers=4) as ex:
            futs = {tag: (out_p, ex.submit(_pack_one, src_p, out_p, tgt)) for tag, src_p, out_p, tgt in jobs}
            for tag, (out_p, fut) in futs.items():
                cls.pack_res[tag] = fut.result()
                cls.paths[tag] = out_p

        # Bob-first conditional build + Carol link on BOTH x86-64 and arm64.
        all_orders = ode_link.orders(HERE / "orders")
        cls.needs = {ode_canon.accord_symbol(GATE_CID): all_orders[ode_canon.accord_symbol(GATE_CID)]}
        cls.order_b = x86_decode_receive.CAROL_EXEC_OCL.read_bytes()
        cls.runners = {}
        cls.libraries = {}
        cls.bob_aud = {}
        cls.exec_paths = {}
        cls.link_res = {}
        for exec_tgt, arch, gate_tag in (("x86-64", "x86_64", "gate_x86"), ("arm64", "arm64", "gate_arm")):
            runner_a = bob_x86_decode_runner.build_runner(exec_tgt, HERE / "orders", x86_decode_receive.CAROL_EXEC_OCL)
            cls.runners[arch] = runner_a
            cls.bob_aud[arch] = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            lib_a = ode_link.archive([cls.paths[gate_tag].read_bytes()])
            cls.libraries[arch] = lib_a
            exec_p = cls.tmp / f"x86-decode-check-{arch}"
            _, cls.link_res[arch] = ode_link.link(
                lib_a, runner_a, cls.needs, cls.order_b, str(exec_p), verifier="both",
            )
            cls.exec_paths[arch] = exec_p

    @classmethod
    def tearDownClass(cls):
        cls.td.cleanup()

    def test_01_cold_pack_bob_first_and_carol_link_both_isas(self):
        one_ocl = x86_decode_receive.ONE_OCL.read_bytes()
        gate_ocl = (HERE / "orders" / f"{GATE_CID}.acc").read_bytes()
        carol_ocl = x86_decode_receive.CAROL_EXEC_OCL.read_bytes()

        for tag, want_cid, want_ocl in (
            ("one_x86", ONE_CID, one_ocl),
            ("one_arm", ONE_CID, one_ocl),
            ("gate_x86", GATE_CID, gate_ocl),
            ("gate_arm", GATE_CID, gate_ocl),
        ):
            r = self.pack_res[tag]
            self.assertEqual(r["verdict"], "shown", f"{tag}: {r}")
            self.assertEqual(r["contract_b32"], want_cid)
            elf = ode_audit.parse_elf64(self.paths[tag].read_bytes())
            self.assertEqual(elf["by_name"][".accord"][0]["body"], want_ocl)
            aud = ode_audit.audit_binary(str(self.paths[tag]), expect_contract=want_cid, verifier="both")
            self.assertEqual(aud["verdict"], "shown")
            self.assertEqual(aud.get("needs", []), [])
            cov = aud["coverage"]
            self.assertEqual(cov["code_bytes"], cov["text_bytes"])

        for arch in ("x86_64", "arm64"):
            ba = self.bob_aud[arch]
            self.assertIsNone(ba["verdict"], f"bob {arch}: {ba}")
            self.assertEqual(ba["errors"], [])
            self.assertEqual(set(ba["requires"]), {GATE_CID})
            lr = self.link_res[arch]
            self.assertEqual(lr["verdict"], "shown", f"link {arch}: {lr}")
            self.assertEqual(lr["contract_b32"], EXEC_CID)
            ea = ode_exec.audit_executable(
                str(self.exec_paths[arch]),
                expect_ocl_path=str(x86_decode_receive.CAROL_EXEC_OCL),
                verifier="both",
            )
            self.assertEqual(ea["verdict"], "shown", f"exec audit {arch}: {ea}")
            self.assertEqual(ea.get("needs", []), [])
            self.assertEqual(ea["coverage"]["code_bytes"], ea["coverage"]["text_bytes"])
            elf = ode_exec.parse_elf64_exec(self.exec_paths[arch].read_bytes())
            self.assertEqual(elf["by_name"][".accord"][0]["body"], carol_ocl)

            # Negative control: linking wrong Alice object (`x86_decode.o` instead of `x86_text_gate.o`) refused.
            wrong_tag = "one_x86" if arch == "x86_64" else "one_arm"
            wrong_lib = ode_link.archive([self.paths[wrong_tag].read_bytes()])
            with self.assertRaises(Exception):
                ode_link.link(
                    wrong_lib, self.runners[arch], self.needs, self.order_b,
                    str(self.tmp / f"bad_link_{arch}"), verifier="both",
                )

            # Negative control: mutating 1 byte of .text in the linked executable refused by BOTH verifiers.
            raw = bytearray(self.exec_paths[arch].read_bytes())
            tsec = elf["by_name"][".text"][0]
            raw[tsec["offset"] + 8] ^= 0x01
            bad_bin = self.tmp / f"tampered_{arch}"
            bad_bin.write_bytes(bytes(raw))
            for v in ("odeverify", "verify2"):
                bad_aud = ode_exec.audit_executable(
                    str(bad_bin), expect_ocl_path=str(x86_decode_receive.CAROL_EXEC_OCL), verifier=v
                )
                self.assertNotEqual(bad_aud["verdict"], "shown", f"{arch}/{v} accepted tampered .text!")

        # Negative control: cross-ISA link mismatch (x86 library + arm64 runner) refused.
        with self.assertRaises(Exception):
            ode_link.link(
                self.libraries["x86_64"], self.runners["arm64"], self.needs, self.order_b,
                str(self.tmp / "bad_cross_arch"), verifier="both",
            )

    def test_02_lean_receipt_and_170_controls_both_isas(self):
        for arch, otag in (("x86_64", "one_x86"), ("arm64", "one_arm")):
            res = x86_decode_receive.run_receipt(
                self.paths[otag], self.exec_paths[arch], controls=True, rebuild=False
            )
            self.assertEqual(res["arch"], arch)
            self.assertEqual(res["controls_total"], 85)
            self.assertEqual(res["controls_refused"], 85)

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64"),
                         "Live native x86-64 Linux execution check")
    def test_03_live_native_x86_decoder_and_exec(self):
        # A. Live ctypes equivalence of x86_decode_one vs core/decode.py
        so_path = self.tmp / "libx86_decode.so"
        subprocess.run(
            ["cc", "-shared", "-o", str(so_path), str(self.paths["one_x86"])],
            check=True,
        )
        lib = ctypes.CDLL(str(so_path))
        fn = getattr(lib, x86_decode_receive.ONE_SYM)
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint64, ctypes.c_uint64]
        fn.restype = ctypes.c_uint64

        def call_one(buf, at=0):
            return int(fn(buf, ctypes.c_uint64(len(buf)), ctypes.c_uint64(at)))

        def _dummy_late(kind, _place, _end):
            if kind == "data4":
                return ("0", "0", "0", "0")
            if kind == "call":
                return ("f",)
            return ("0",)

        def check_eq(buf, at=0, tag=""):
            got = call_one(buf, at)
            ref = None if at >= len(buf) else x86_decode.decode_with_need(buf, at, 0, _dummy_late)
            if ref is None:
                self.assertEqual(got, 0, f"{tag}: decoded {buf[at:].hex()} as {got:#x}, core/decode rejected")
            else:
                rlen, _, rneed = ref
                self.assertNotEqual(got, 0, f"{tag}: rejected {buf[at:].hex()}, core/decode accepted len={rlen}")
                self.assertEqual(got & 0xF, rlen, f"{tag}: len mismatch on {buf[at:].hex()}")
                self.assertEqual((got >> 4) & 0xF, NEED_CODE[rneed], f"{tag}: need mismatch on {buf[at:].hex()}")

        # 1. All canonical ways of core/x86.tab + all strict prefixes + byte flips
        matched_ways = set()
        for idx, way in enumerate(x86_decode.WAYS):
            enc = _sample_way_bytes(idx, way)
            got = call_one(enc, 0)
            self.assertEqual((got >> 8) & 0xFF, idx + 1, f"wayId mismatch for way {idx + 1} ({way.row.name})")
            self.assertEqual(got & 0xF, len(enc), f"len mismatch for way {idx + 1} ({way.row.name})")
            self.assertEqual((got >> 4) & 0xF, NEED_CODE[way.need], f"need mismatch for way {idx + 1}")
            matched_ways.add((got >> 8) & 0xFF)
            # Check trailing bytes don't alter prefix decoding
            self.assertEqual(call_one(b"\x90" + enc + b"\xcc\xcc", 1), got)
            # Check every strict prefix truncation against core/decode.py
            for k in range(len(enc)):
                check_eq(enc[:k], 0, f"trunc({idx + 1},{k})")
            # Check single-byte XOR perturbations
            for p in range(len(enc)):
                mut = bytearray(enc)
                mut[p] ^= 0x01
                check_eq(bytes(mut), 0, f"flip({idx + 1},{p})")
        self.assertEqual(len(matched_ways), len(x86_decode.WAYS))

        # 2. 10,000 deterministic random buffers
        rng = random.Random(20261219)
        for i in range(10000):
            n = rng.randint(0, 16)
            buf = rng.randbytes(n)
            check_eq(buf, 0, f"rand{i}")

        # 3. Every instruction of our real x86-64 ELF64 binaries
        for label, elf_p, is_exec in (
            ("x86-decode-check-x86", self.exec_paths["x86_64"], True),
            ("x86_decode_x86.o", self.paths["one_x86"], False),
            ("x86_text_gate_x86.o", self.paths["gate_x86"], False),
        ):
            elf = ode_exec.parse_elf64_exec(elf_p.read_bytes()) if is_exec else ode_audit.parse_elf64(elf_p.read_bytes())
            text = elf["by_name"][".text"][0]["body"]
            off = 0
            while off < len(text):
                check_eq(text, off, f"{label}@{off}")
                got = call_one(text, off)
                self.assertGreater(got & 0xF, 0)
                off += got & 0xF
            self.assertEqual(off, len(text))

        # B. Live zero-libc x86-decode-check-x86 execution
        bin_x86 = self.exec_paths["x86_64"]

        # Self-decoding real x86-64 binaries (ET_EXEC & ET_REL) across ALL 10 policies '0'..'9'
        for real_p in (self.exec_paths["x86_64"], self.paths["one_x86"], self.paths["gate_x86"]):
            raw = real_p.read_bytes()
            for pol in b"0123456789":
                rc, out, err = _run_exec(bin_x86, bytes([pol]) + raw)
                self.assertEqual((rc, out, err), (0, b"1\n", b""), f"failed on {real_p.name} pol={chr(pol)}")

        # 13-byte chunked pipe on x86-decode-check-x86
        rc, out, err = _run_exec(bin_x86, b"0" + self.exec_paths["x86_64"].read_bytes(), chunk_size=13)
        self.assertEqual((rc, out, err), (0, b"1\n", b""))

        # Full sse41 / avx / avx2 / avx512 / sha policy matrix ('0'..'9')
        b_ret = b"\xc3"
        b_sse41 = _sample_way_bytes(139, x86_decode.WAYS[139])    # pshufb128 (needs=sse41)
        b_avx = _sample_way_bytes(126, x86_decode.WAYS[126])      # vpaddd128 (needs=avx)
        b_avx2 = _sample_way_bytes(151, x86_decode.WAYS[151])     # vpblendd128 (needs=avx2)
        b_avx512 = _sample_way_bytes(175, x86_decode.WAYS[175])   # vpaddd512 (needs=avx512)
        b_sha = _sample_way_bytes(156, x86_decode.WAYS[156])      # sha256rnds2 (needs=sha)

        matrix = [
            ("base", b_ret, "0123456789"),
            ("sse41", b_sse41 + b_ret, "12346789"),
            ("avx", b_avx + b_ret, "234789"),
            ("avx2", b_avx2 + b_ret, "3489"),
            ("avx512", b_avx512 + b_ret, "49"),
            ("sha", b_sha + b_ret, "56789"),
            ("avx2+sha", b_avx2 + b_sha + b_ret, "89"),
            ("avx512+sha", b_avx512 + b_sha + b_ret, "9"),
        ]
        for label, code, allowed_pols in matrix:
            elf_b = _build_min_x86_elf(code)
            for pol in "0123456789":
                want = b"1\n" if pol in allowed_pols else b"0\n"
                rc, out, err = _run_exec(bin_x86, pol.encode("ascii") + elf_b)
                self.assertEqual((rc, out, err), (0, want, b""), f"policy {pol} on {label}")

        # All 1..15-byte NOP forms + valid in-bounds rel8/rel32 branches & ET_REL/ET_EXEC call
        all_nops = b"".join(_sample_way_bytes(i, x86_decode.WAYS[i]) for i in range(89, 105))
        rc, out, err = _run_exec(bin_x86, b"0" + _build_min_x86_elf(all_nops + b_ret))
        self.assertEqual((rc, out, err), (0, b"1\n", b""))
        # In-bounds jmp rel8 (+0 -> ret), je rel8 (+0 -> ret), jmp rel32 (+0 -> ret), call rel32 (+0 -> ret in ET_EXEC)
        good_br = b"\xeb\x00\x74\x00\xe9\x00\x00\x00\x00\xe8\x00\x00\x00\x00\xc3"
        for et in (1, 2):
            rc, out, err = _run_exec(bin_x86, b"0" + _build_min_x86_elf(good_br, e_type=et))
            self.assertEqual((rc, out, err), (0, b"1\n", b""), f"good branches failed for e_type={et}")
        # In ET_REL, call rel32 with OOB reloc placeholder (0x1234) is allowed; in ET_EXEC it is rejected!
        call_reloc = b"\xe8\x34\x12\x00\x00\xc3"
        self.assertEqual(_run_exec(bin_x86, b"0" + _build_min_x86_elf(call_reloc, e_type=1)), (0, b"1\n", b""))
        self.assertEqual(_run_exec(bin_x86, b"0" + _build_min_x86_elf(call_reloc, e_type=2)), (0, b"0\n", b""))

        # 25+ adversarial negative controls (every single one must exit 0 with stdout "0\n")
        bad_cases = [
            ("empty", b""),
            ("only_policy", b"0"),
            ("short_64", b"0" + b"\x7fELF" + b"\x00" * 60),
            ("bad_policy_slash", b"/" + self.exec_paths["x86_64"].read_bytes()),
            ("bad_policy_colon", b":" + self.exec_paths["x86_64"].read_bytes()),
            ("arm64_exec", b"0" + self.exec_paths["arm64"].read_bytes()),
            ("arm64_rel", b"0" + self.paths["one_arm"].read_bytes()),
            ("wrong_etype_dyn", b"0" + _build_min_x86_elf(b_ret, e_type=3)),
            ("wrong_emachine", b"0" + _build_min_x86_elf(b_ret, e_machine=183)),
            ("missing_text", b"0" + _build_min_x86_elf(b_ret, drop_text=True)),
            ("dup_text", b"0" + _build_min_x86_elf(b_ret, dup_text=True)),
            ("extra_exec_sec", b"0" + _build_min_x86_elf(b_ret, extra_exec=True)),
            ("empty_text", b"0" + _build_min_x86_elf(b"")),
            ("ud2", b"0" + _build_min_x86_elf(b"\x0f\x0b\xc3")),
            ("int3", b"0" + _build_min_x86_elf(b"\xcc\xc3")),
            ("hlt", b"0" + _build_min_x86_elf(b"\xf4\xc3")),
            ("push_rsp", b"0" + _build_min_x86_elf(b"\x54\xc3")),
            ("truncated_mov_imm64", b"0" + _build_min_x86_elf(b"\x48\xb8\x01\x02")),
            ("redundant_rex_40", b"0" + _build_min_x86_elf(b"\x40\x89\xc0\xc3")),
            ("noncanon_vex3", b"0" + _build_min_x86_elf(b"\xc4\xe1\x79\xef\xc0\xc3")),
            ("noncanon_disp8_zero", b"0" + _build_min_x86_elf(b"\x48\x8b\x40\x00\xc3")),
            ("oob_jmp_rel8_fwd", b"0" + _build_min_x86_elf(b"\xeb\x01\xc3")),
            ("oob_jmp_rel8_back", b"0" + _build_min_x86_elf(b"\xeb\xfd\xc3")),
            ("oob_je_rel8_fwd", b"0" + _build_min_x86_elf(b"\x74\x01\xc3")),
            ("oob_jne_rel8_back", b"0" + _build_min_x86_elf(b"\x75\xfd\xc3")),
            ("oob_je_rel32_fwd", b"0" + _build_min_x86_elf(b"\x0f\x84\x01\x00\x00\x00\xc3")),
            ("oob_jb_rel32_back", b"0" + _build_min_x86_elf(b"\x0f\x82\xf9\xff\xff\xff\xc3")),
            ("oob_jmp_rel32_fwd_exec", b"0" + _build_min_x86_elf(b"\xe9\x01\x00\x00\x00\xc3", e_type=2)),
            ("oob_jmp_rel32_back_exec", b"0" + _build_min_x86_elf(b"\xe9\xfa\xff\xff\xff\xc3", e_type=2)),
        ]
        for name, payload in bad_cases:
            rc, out, err = _run_exec(bin_x86, payload)
            self.assertEqual((rc, out, err), (0, b"0\n", b""), f"control {name} not refused: rc={rc} out={out!r}")

        # Exact max stdin (1,769,472 B -> exit 0, "0\n") and oversized fail-stop (1,769,473 B -> exit 1, b"")
        rc, out, err = _run_exec(bin_x86, b"0" + b"\x00" * (MAX_STDIN - 1))
        self.assertEqual((rc, out, err), (0, b"0\n", b""))
        rc, out, err = _run_exec(bin_x86, b"0" + b"\x00" * MAX_STDIN)
        self.assertEqual((rc, out, err), (1, b"", b""))


if __name__ == "__main__":
    unittest.main(verbosity=2)
