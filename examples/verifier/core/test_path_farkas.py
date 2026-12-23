"""Dual-ISA verification and native execution tests for `path_farkas.ode`:
verifier-synthesized 254-bit Farkas dead-branch refutation verifier (`needs=[]`,
O(1) stack).

Populates `row.ode`'s 128 KiB binary arena exclusively from verified symbolic
path constraints (`facts`) and the dead branch edge (`dead_hdr`), accepting zero
author-supplied `d`/`g` rows from Alice, and checks Alice's `q` Farkas certificate(s)
via `row.check_q_line` across concrete, self-relational, multi-branch, and
transitive contradictions, while refusing reachable branches and fake/smuggled
proofs."""
import ctypes
import os
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "arm64", "core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402

EXPECTED_CID = "ak3jaeogyivc2x4qaa4s4fdcirugjxytnpsmq63axb3onshz36vq"


def _cmp(kind: int, ta: int, va: int, tb: int, vb: int) -> bytes:
    return struct.pack("<8I", kind, ta, va, tb, vb, 0, 0, 0)


def _aff3(kind: int, vd: int, ta: int, va: int, tb: int, vb: int) -> bytes:
    return struct.pack("<8I", kind, vd, ta, va, tb, vb, 0, 0)


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "path_farkas.ode"), str(out_obj),
            fn_name="check_dead_branch", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestPathFarkas(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_pathfarkas_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"pf_{arch}.o"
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
    def test_02_native_sound_dead_branch_refutations_and_negatives(self):
        with tempfile.TemporaryDirectory(prefix="ode_pfnat_") as td:
            so = Path(td) / "pf.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)
            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
            ]
            fn.restype = ctypes.c_uint64

            def run(facts: bytes, dead: bytes, q: bytes) -> int:
                fb = (ctypes.c_ubyte * max(1, len(facts))).from_buffer_copy(facts or b"\x00")
                db = (ctypes.c_ubyte * max(1, len(dead))).from_buffer_copy(dead or b"\x00")
                qb = (ctypes.c_ubyte * max(1, len(q))).from_buffer_copy(q or b"\x00")
                return int(fn(fb, len(facts), db, len(dead), qb, len(q)))

            # 1. Concrete `10 == 20` -> row 0 is `10 - 20 = -10 >= 0`, refuted by `q 0`
            self.assertEqual(run(b"", _cmp(1, 0, 10, 0, 20), b"q 0\n"), 1)
            # Reachable `10 == 10` -> NOT refutable!
            self.assertEqual(run(b"", _cmp(1, 0, 10, 0, 10), b"q 0\n"), 0)

            # 2. Symbolic `x1 != x1` (`kind == 2`): TWO `q` lines refuting `x1 < x1` and `x1 > x1`
            self.assertEqual(run(b"", _cmp(2, 1, 1, 1, 1), b"q 0\nq 0\n"), 1)
            # Missing 2nd `q` line -> refused
            self.assertEqual(run(b"", _cmp(2, 1, 1, 1, 1), b"q 0\n"), 0)

            # 3. Path fact `x1 < x2` + dead edge `x1 >= x2`: row 0 `(x2 - x1 - 1 >= 0)`, row 1 `(x1 - x2 >= 0)` -> `q 0 1`
            self.assertEqual(run(_cmp(3, 1, 1, 1, 2), _cmp(6, 1, 1, 1, 2), b"q 0 1\n"), 1)
            # Reachable `x1 <= x2` under `x1 < x2` -> refused!
            self.assertEqual(run(_cmp(3, 1, 1, 1, 2), _cmp(4, 1, 1, 1, 2), b"q 0 1\n"), 0)

            # 4. Transitive 3-var chain: `x1 < x2` & `x2 < x3` & dead `x3 <= x1` -> `q 0 1 2` (`-2 < 0`)
            f_chain = _cmp(3, 1, 1, 1, 2) + _cmp(3, 1, 2, 1, 3)
            self.assertEqual(run(f_chain, _cmp(4, 1, 3, 1, 1), b"q 0 1 2\n"), 1)
            # Reachable `x1 < x3` under `x1 < x2 && x2 < x3` -> refused!
            self.assertEqual(run(f_chain, _cmp(3, 1, 1, 1, 3), b"q 0 1 2\n"), 0)

            # 5. Disjunctive `x1 != x2` under `x1 == x2` (rows 0: x1-x2>=0, 1: x2-x1>=0):
            #    Branch A (`x1 < x2`, row 2: x2-x1-1>=0): `q 0 2` -> `-1 < 0`
            #    Branch B (`x1 > x2`, row 2: x1-x2-1>=0): `q 1 2` -> `-1 < 0`
            self.assertEqual(run(_cmp(1, 1, 1, 1, 2), _cmp(2, 1, 1, 1, 2), b"q 0 2\nq 1 2\n"), 1)
            # Under `x1 <= x2` ONLY (`x1 < x2` is reachable!), MUST be refused!
            self.assertEqual(run(_cmp(4, 1, 1, 1, 2), _cmp(2, 1, 1, 1, 2), b"q 0 1\nq 0 1\n"), 0)

            # 6. Adversarial smuggling of author-supplied `d`/`g` lines or bad row IDs -> refused!
            self.assertEqual(run(b"", _cmp(1, 0, 10, 0, 10), b"d -1\nq 0\n"), 0)
            self.assertEqual(run(b"", _cmp(1, 0, 10, 0, 10), b"g -1\nq 0\n"), 0)
            self.assertEqual(run(b"", _cmp(1, 0, 10, 0, 20), b"q 99\n"), 0)

            # 7. Gap #2: 3-term affine SSA equalities (`kind = 7` add, `kind = 8` sub):
            #    (a) `x1 <= 99` (row 0), `x2 <= 49` (row 1), `x3 == x1 + x2` (row 2: x3-x1-x2>=0, row 3: x1+x2-x3>=0),
            #        dead `x3 >= 200` (row 4: x3-200>=0) -> `q 0 1 3 4` (`99 + 49 - 200 = -52 < 0`)!
            f_add = _cmp(4, 1, 1, 0, 99) + _cmp(4, 1, 2, 0, 49) + _aff3(7, 3, 1, 1, 1, 2)
            self.assertEqual(run(f_add, _cmp(6, 1, 3, 0, 200), b"q 0 1 3 4\n"), 1)
            #        Reachable `x3 >= 100` (99 + 49 = 148 >= 100!) MUST be refused!
            self.assertEqual(run(f_add, _cmp(6, 1, 3, 0, 100), b"q 0 1 3 4\n"), 0)
            #    (b) Duplicate-column merge `x3 == x1 + x1` with `x1 <= 50` (row 0), dead `x3 >= 101` (row 3):
            #        row 2 is `2*x1 - x3 >= 0` -> `q 0 0 2 3` (`2*(50-x1) + (2*x1-x3) + (x3-101) = -1 < 0`)!
            f_dbl = _cmp(4, 1, 1, 0, 50) + _aff3(7, 3, 1, 1, 1, 1)
            self.assertEqual(run(f_dbl, _cmp(6, 1, 3, 0, 101), b"q 0 0 2 3\n"), 1)
            #    (c) Subtraction `x3 == x1 - x2` with `x1 >= 100` (row 0), `x2 <= 40` (row 1),
            #        dead `x3 < 60` (row 4: 59 - x3 >= 0); row 2 is `x3 + x2 - x1 >= 0` -> `q 0 1 2 4` (`-1 < 0`)!
            f_sub = _cmp(6, 1, 1, 0, 100) + _cmp(4, 1, 2, 0, 40) + _aff3(8, 3, 1, 1, 1, 2)
            self.assertEqual(run(f_sub, _cmp(3, 1, 3, 0, 60), b"q 0 1 2 4\n"), 1)
            #    (d) Exact self-cancellation `x3 == x1 - x1` (row 1: `-x3 >= 0`), dead `x3 >= 1` (row 2: `x3 - 1 >= 0`):
            self.assertEqual(run(_aff3(8, 3, 1, 1, 1, 1), _cmp(6, 1, 3, 0, 1), b"q 1 2\n"), 1)


if __name__ == "__main__":
    unittest.main()
