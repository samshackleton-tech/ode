"""Dual-ISA verification and native differential tests for `x86_tab_parse.ode`:
parses raw `core/x86.tab` text directly into an `[8192]u8` binary table arena
(`2 >> 1` twin of `arm64_tab_parse.ode`, zero `.btab` compiler in Carol's reliance set)."""
import ctypes
import os
import platform
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
if str(ROOT / "lang") not in sys.path:
    sys.path.insert(0, str(ROOT / "lang"))

import ode_audit  # noqa: E402

EXPECTED_CID = "sw33fo77ucby7r6xwo2gmi2zl722acswkgn2tgptfkx3kd37rhya"

VEX_MAP = {
    "VEX.128.0F.W0":      (2, 0, 1),
    "VEX.128.66.0F.W0":   (2, 2, 1),
    "VEX.128.66.0F.W1":   (2, 3, 1),
    "VEX.128.66.0F38.W0": (2, 2, 2),
    "VEX.128.66.0F3A.W0": (2, 2, 3),
    "VEX.128.F3.0F.W0":   (2, 4, 1),
    "EVEX.128.66.0F.W0":  (3, 2, 1),
    "EVEX.512.66.0F.W0":  (3, 66, 1),
    "EVEX.512.66.0F.W1":  (3, 67, 1),
    "EVEX.512.66.0F38.W0": (3, 66, 2),
    "EVEX.512.66.0F3A.W0": (3, 66, 3),
    "EVEX.512.F3.0F.W0":  (3, 68, 1),
}
IMM_MAP = {"ib": 1, "sb": 2, "cb": 3, "id": 4, "sd": 5, "iq": 6, "rel8": 7, "rel32": 8}
NEEDS_MAP = {"needs=sse41": 1, "needs=avx": 2, "needs=avx2": 3, "needs=avx512": 4, "needs=sha": 5}
OP_KIND = {
    "reg": 1, "reg8": 2, "rm": 3, "rm8": 4, "mem": 5, "vvvv": 6, "k": 7, "r": 8,
    "imm": 9, "rel": 10, "data": 11, "data1": 12, "data4": 13, "data16": 14,
    "call": 15, "D": 16, "I": 17,
}


def _ref_parse(raw: bytes):
    def is_hex2(t):
        return len(t) == 2 and all(c in "0123456789ABCDEF" for c in t)
    ways = []
    nrows = 0
    for ln in raw.decode("utf-8").splitlines():
        s = ln.strip()
        if not s or s.startswith("#") or s.startswith("+"):
            continue
        if "|" in ln and not ln.startswith(" "):
            nrows += 1
            continue
        assert s.startswith("="), ln
        body = s[1:]
        if ";" not in body:
            enc = body.split()
            ways.append((nrows - 1, 0, 0, 0, 0, 0, 0, 0, 0, len(enc), [int(x, 16) for x in enc]))
            continue
        enc_s, op_s = body.split(";", 1)
        kind, flags, mp, op, mreg, imm, needs = 1, 0, 0, 0, 0, 0, 0
        stage = 0
        for t in enc_s.split():
            if stage == 0 and kind == 1 and t == "66": flags |= 2
            elif stage == 0 and kind == 1 and t == "F3": flags |= 4
            elif stage == 0 and kind == 1 and t == "REX.W": flags |= 1
            elif stage == 0 and kind == 1 and t in VEX_MAP:
                kind, fl, mp = VEX_MAP[t]; flags |= fl
            elif stage == 0 and kind == 1 and mp == 0 and t == "0F": mp = 1; stage = 1
            elif stage == 1 and t == "38": mp = 2; stage = 0
            elif stage == 1 and t == "3A": mp = 3; stage = 0
            elif stage <= 1 and is_hex2(t): op = int(t, 16); stage = 2
            elif stage <= 1 and len(t) == 4 and is_hex2(t[:2]) and t[2:] == "+r":
                op = int(t[:2], 16); flags |= 8; stage = 2
            elif stage == 2 and t == "/r": flags |= 16
            elif stage == 2 and len(t) == 2 and t[0] == "/" and "0" <= t[1] <= "7":
                flags |= 48; mreg = int(t[1])
            elif stage == 2 and t in ("d8*4", "d8*64"): flags |= 128
            elif stage == 2 and t in IMM_MAP: imm = IMM_MAP[t]; stage = 3
            else: raise AssertionError((t, stage, ln))
        op_pairs = []
        for o in op_s.split():
            if o in NEEDS_MAP: needs = NEEDS_MAP[o]
            else:
                k, v = o.split("=", 1)
                op_pairs.append((OP_KIND[k], ord(v[0])))
        ways.append((nrows - 1, kind, flags, mp, op, mreg, imm, needs, len(op_pairs), 0, op_pairs))
    return nrows, ways


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "x86_tab_parse.ode"), str(out_obj),
            fn_name="x86_tab_parse", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestX86TabParse(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_x86tp_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"x86tp_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(arch, p)

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_cold_dual_isa_pack_and_audit(self):
        cids = {}
        for arch in ("x86_64", "arm64"):
            res = self.res[arch]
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
    def test_02_native_differential_against_core_x86_tab(self):
        raw = (ROOT / "core" / "x86.tab").read_bytes()
        ref_nrows, ref_ways = _ref_parse(raw)
        with tempfile.TemporaryDirectory(prefix="ode_x86tpnat_") as td:
            so = Path(td) / "x86tp.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = None

            def run(buf_bytes: bytes) -> bytes:
                tab = (ctypes.c_ubyte * 8192)()
                sb = (ctypes.c_ubyte * max(1, len(buf_bytes))).from_buffer_copy(buf_bytes or b"\x00")
                fn(tab, sb, len(buf_bytes))
                return bytes(tab)

            # 1. Full differential check across ALL 125 rows and ALL 195 ways of live core/x86.tab!
            got = run(raw)
            self.assertEqual(got[8160], 0)
            self.assertEqual(got[8161], ref_nrows)
            self.assertEqual(got[8162], len(ref_ways))
            for i, exp in enumerate(ref_ways):
                b = i * 32
                row_id, kind, flags, mp, op, mreg, imm, needs, nops, ll, extra = exp
                self.assertEqual(
                    tuple(got[b:b + 10]),
                    (row_id, kind, flags, mp, op, mreg, imm, needs, nops, ll),
                    f"way {i} header mismatch",
                )
                if kind == 0:
                    self.assertEqual(list(got[b + 10:b + 10 + ll]), extra, f"way {i} lit bytes mismatch")
                else:
                    for k, (ok, ov) in enumerate(extra):
                        self.assertEqual((got[b + 10 + 2 * k], got[b + 11 + 2 * k]), (ok, ov), f"way {i} op {k}")

            # 2. Negative controls: malformed hex, unknown token, way before any row
            self.assertEqual(run(b"r | a | b | c\n = ZZ\n")[8160], 1)
            self.assertEqual(run(b"r | a | b | c\n = BOGUS 01 /r ; reg=D\n")[8160], 1)
            self.assertEqual(run(b" = 90\n")[8160], 1)


if __name__ == "__main__":
    unittest.main()
