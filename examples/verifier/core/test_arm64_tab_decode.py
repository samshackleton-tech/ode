"""Dual-ISA verification and native differential tests for the table-driven
AArch64 instruction decoder (`arm64_tab_decode_spec.ode`, `arm64_tab_decode.ode`)."""
import ctypes
import os
import platform
import random
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "core", "arm64"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import ode_tool  # noqa: E402
import table as tab_mod  # noqa: E402
import word as arm64_word  # noqa: E402

EXPECTED_CID = "dzpr6k4yn7kglhk33amknmwxgst7emxfrvosokcfsixxej5w4irq"
SLOT_LETTER = ["D", "S", "P", "B", "X", "Y", "Z", "I", "K", "N"]
LETTER_SLOT = {ch: i for i, ch in enumerate(SLOT_LETTER)}
RULE_KIND = {"times": 1, "from": 2, "is": 3, "pc": 4}


def pack_arm64_table(all_ways) -> bytes:
    """Encode `arm64/arm64.tab` ways into the `[8192]u8` (128 * 64 B) table layout."""
    assert len(all_ways) <= 128, f"too many ways: {len(all_ways)}"
    buf = bytearray(8192)
    for idx, w in enumerate(all_ways):
        base = idx * 64
        fields = list(w.fields.items())
        rules = []
        for placeholder, rs in w.rules.items():
            for field_ch, how, k in rs:
                rules.append((RULE_KIND[how], ord(placeholder), ord(field_ch), k))
        assert len(fields) <= 6, f"{w.row.name}: {len(fields)} fields"
        assert len(rules) <= 4, f"{w.row.name}: {len(rules)} rules"
        struct.pack_into("<IIBBBB", buf, base, w.mask, w.value, len(fields), len(rules), 0, 1)
        for fi, (ch, (low, width)) in enumerate(fields):
            struct.pack_into("<BBBB", buf, base + 12 + fi * 4, ord(ch), low, width, 0)
        for ri, (kind, target_ch, field_ch, k) in enumerate(rules):
            struct.pack_into("<BBBB", buf, base + 36 + ri * 4, kind, target_ch, field_ch, k)
    return bytes(buf)


def decode_res(raw: bytes, nways: int):
    """Decode the 96-byte output buffer into `(way_idx, bind)` or `None`."""
    slots = struct.unpack_from("<12Q", raw, 0)
    way_idx = slots[11]
    if way_idx >= nways:
        return None
    pres = slots[10]
    bind = {}
    for s, ch in enumerate(SLOT_LETTER):
        if (pres >> s) & 1:
            v = slots[s]
            if s < 4:
                bind[ch] = f"x{v}"
            else:
                bind[ch] = v
    return way_idx, bind


def _normalize_bind(way, bind: dict) -> dict:
    """Convert signed `pc` offsets from `arm64/word.py` to u64 two's complement."""
    out = {}
    for k, v in bind.items():
        if isinstance(v, int) and v < 0:
            out[k] = v & 0xFFFFFFFFFFFFFFFF
        else:
            out[k] = v
    return out


def _random_bind(rng: random.Random, way) -> dict:
    """Build a valid random binding for `way` that `arm64/word.py` encodes."""
    bind = {}
    for ch, (_low, width) in way.fields.items():
        if ch in arm64_word.REGISTER:
            bind[ch] = f"x{rng.randrange(31)}"
        elif ch.isupper():
            bind[ch] = rng.randrange(1 << width)
    for placeholder, rs in way.rules.items():
        field_ch, how, k = rs[0]
        _low, width = way.fields[field_ch]
        if how == "times":
            bind[placeholder] = rng.randrange(1 << width) * k
        elif how == "is":
            if placeholder in arm64_word.REGISTER:
                bind[placeholder] = bind.get(placeholder, f"x{rng.randrange(31)}")
            else:
                bind[placeholder] = rng.randrange(1 << width)
        elif how == "pc":
            lo = -(1 << (width - 1))
            hi = (1 << (width - 1)) - 1
            bind[placeholder] = rng.randint(lo, hi) * k
        elif how == "from":
            # Choose a value valid for all `from` rules sharing this placeholder
            lo, hi = 0, (1 << 32)
            for f2, h2, k2 in rs:
                assert h2 == "from"
                _, w2 = way.fields[f2]
                lo = max(lo, k2 - ((1 << w2) - 1))
                hi = min(hi, k2)
            bind[placeholder] = rng.randint(lo, hi)
    return bind


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "arm64_tab_decode.ode"), str(out_obj),
            fn_name="arm64_decode_word", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestArm64TabDecode(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_a64_tab_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"arm64_tab_{arch}.o")
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_CID, res)
                self.assertEqual(res["obligations"]["needs"], [], res)
                cov = res["coverage"]
                self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
                self.assertEqual(cov["undef_symbols"], 0, cov)
                self.assertEqual(cov["hooks"], 0, cov)
                cids[arch] = res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86-64 Linux only")
    def test_02_native_differential_all_83_rows_and_random(self):
        rows = tab_mod.read(str(ROOT / "arm64" / "arm64.tab"))
        all_ways = arm64_word.ways(rows)
        way_by_row = {}
        for idx, w in enumerate(all_ways):
            way_by_row.setdefault(w.row.name, []).append(idx)
        tab_bytes = pack_arm64_table(all_ways)
        nways = len(all_ways)

        with tempfile.TemporaryDirectory(prefix="ode_a64_nat_") as td:
            tdp = Path(td)
            obj, so = tdp / "dec.o", tdp / "dec.so"
            self.assertEqual(_pack("x86_64", obj)["verdict"], "shown")
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(obj), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)
            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint32]
            fn.restype = None

            tab_buf = (ctypes.c_ubyte * 8192).from_buffer_copy(tab_bytes)
            res_buf = (ctypes.c_ubyte * 96)()

            def run_native(insn_u32: int):
                fn(res_buf, tab_buf, nways, insn_u32)
                return decode_res(bytes(res_buf), nways)

            rng = random.Random(20261222)
            # 1. All 83 ways x 100 valid random instances = 8,300 instructions
            checked_valid = 0
            for idx, w in enumerate(all_ways):
                for _ in range(100):
                    bind = _random_bind(rng, w)
                    word_bytes = arm64_word.encode(w, bind)
                    insn = int.from_bytes(word_bytes, "little")
                    ref = arm64_word.decode(all_ways, word_bytes)
                    got = run_native(insn)
                    self.assertIsNotNone(ref, f"word.py failed on {w.row.name} {bind}")
                    self.assertIsNotNone(got, f"native failed on {w.row.name} insn=0x{insn:08x} {bind}")
                    ref_row, ref_bind = ref
                    got_idx, got_bind = got
                    self.assertEqual(all_ways[got_idx].row.name, ref_row.name, f"insn=0x{insn:08x}")
                    self.assertEqual(got_bind, _normalize_bind(all_ways[got_idx], ref_bind), f"{ref_row.name} insn=0x{insn:08x}")
                    checked_valid += 1
            self.assertEqual(checked_valid, len(all_ways) * 100)

            # 2. 2,000 random 32-bit words + targeted edge cases (r31, conflicting fields, 0, 0xFFFFFFFF)
            edge_words = [0, 0xFFFFFFFF, 0xD65F03C0, 0x14000000, 0x17FFFFFF]
            # lsl_ri with r=0, s=0 (conflict) and ror32_rri with p != S (conflict) and D=31 (r31)
            for w in all_ways:
                edge_words.append(w.value)
                edge_words.append(w.value | 31)
            for _ in range(2000):
                edge_words.append(rng.getrandbits(32))

            for insn in edge_words:
                word_bytes = insn.to_bytes(4, "little")
                ref = arm64_word.decode(all_ways, word_bytes)
                got = run_native(insn)
                if ref is None:
                    self.assertIsNone(got, f"expected None on 0x{insn:08x}, got {got}")
                else:
                    self.assertIsNotNone(got, f"expected {ref} on 0x{insn:08x}, got None")
                    ref_row, ref_bind = ref
                    got_idx, got_bind = got
                    self.assertEqual(all_ways[got_idx].row.name, ref_row.name, f"insn=0x{insn:08x}")
                    self.assertEqual(got_bind, _normalize_bind(all_ways[got_idx], ref_bind), f"insn=0x{insn:08x}")

    def test_03_negative_contract_mutation_refused(self):
        src = (HERE / "arm64_tab_decode.ode").read_text(encoding="utf-8")
        # Corrupt the top-level postcondition: pass `1` instead of `0` as starting way
        bad = src.replace(
            "ensures res == sp.decode_scan(tab, nways, u64(insn), 0, nways, old(res))",
            "ensures res == sp.decode_scan(tab, nways, u64(insn), 1, nways, old(res))",
            1,
        )
        self.assertNotEqual(bad, src)
        with tempfile.TemporaryDirectory(prefix="ode_a64_neg_") as td:
            tdp = Path(td)
            (tdp / "arm64_tab_decode_spec.ode").write_text(
                (HERE / "arm64_tab_decode_spec.ode").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            bad_path = tdp / "arm64_tab_decode.ode"
            bad_path.write_text(bad, encoding="utf-8")
            old = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                r = ode_tool.run_check(str(bad_path), fn_names=["arm64_decode_word"], target="arm64", verifier="both")
            finally:
                if old is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old
            self.assertNotEqual(r["verdict"], "shown", r)


if __name__ == "__main__":
    unittest.main()
