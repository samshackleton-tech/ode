"""Dual-ISA verification and native execution tests for `cfg_verify.ode`:
pure-Ode deterministic CFG + loop-join + well-founded decrease + dead-branch
254-bit Farkas refutation + constant-time noninterference verifier (`needs=[]`)."""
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
for d in ("lang", "examples/verifier/core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import test_row  # noqa: E402

EXPECTED_CID = "ragtyrndt62at42cd5p7y5bffh2y32r6z2pduqgyyr3t4z2dmoia"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "cfg_verify.ode"), str(out_obj),
            fn_name="cfg_verify_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _prog(insns) -> bytes:
    return b"".join(struct.pack("<4I", op, a, b, c) for op, a, b, c in insns)


class TestCfgVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_cfgv_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"cfgv_{arch}.o"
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
    def test_02_native_cfg_branches_loops_farkas_and_noninterference(self):
        with tempfile.TemporaryDirectory(prefix="ode_cfgvnat_") as td:
            so = Path(td) / "cfgv.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            # Extract a REAL live Report-269 Farkas refutation stream from `cfgv_x86.o` itself!
            elf = ode_audit.parse_elf64(self.objs["x86_64"].read_bytes())
            prf_txt = elf["by_name"][".accord.proof"][0]["body"].decode("utf-8")
            good_farkas, n_grp = test_row._pack_stream_batches(test_row._extract_proof_groups(prf_txt)[:1])[0]
            self.assertGreater(n_grp, 0)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
            ]
            fn.restype = ctypes.c_uint64

            def run(prog: bytes, pops: bytes, farkas: bytes = b"") -> int:
                pb = (ctypes.c_ubyte * max(1, len(prog))).from_buffer_copy(prog or b"\x00")
                ob = (ctypes.c_ubyte * max(1, len(pops))).from_buffer_copy(pops or b"\x00")
                fb = (ctypes.c_ubyte * max(1, len(farkas))).from_buffer_copy(farkas or b"\x00")
                return int(fn(pb, len(prog), ob, len(pops), fb, len(farkas)))

            # 1. Diamond branch (clean inputs), both edges live (1, 1), both return clean concrete -> 0 (shown)!
            diamond = _prog([
                (1, 0, 5, 1),      # pc 0: r0 = 5 (clean)
                (1, 1, 5, 1),      # pc 1: r1 = 5 (clean)
                (10, 0, 1, 0),     # pc 2: CMP r0, r1
                (20, 1, 4, 5),     # pc 3: BRANCH eq -> tgt=4, fall=5
                (18, 0, 1, 1),     # pc 4: RET_CHECK r0 clean & const
                (18, 1, 1, 1),     # pc 5: RET_CHECK r1 clean & const
            ])
            self.assertEqual(run(diamond, bytes([1, 1])), 0)

            # 2. Sound Farkas dead branch (`5 != 5` fall-through refuted by `q 0\nq 0\n`) -> 0!
            #    Without valid Farkas refutation -> 10 (refused)!
            self.assertEqual(run(diamond, bytes([1, 0]), b"q 0\nq 0\n"), 0)
            self.assertEqual(run(diamond, bytes([1, 0]), b""), 10)

            # 2b. Multi-branch relational contradiction (`sym#1 < sym#2` on fall-through of `r0 < r1` -> `r0 >= r1`):
            #     second `BRANCH lt` taken edge (`r0 < r1`) is refuted against recorded path fact via `q 0 1\n`!
            rel_dead = _prog([
                (2, 0, 1, 1),      # pc 0: r0 = sym#1 (clean)
                (2, 1, 2, 1),      # pc 1: r1 = sym#2 (clean)
                (10, 0, 1, 0),     # pc 2: CMP r0, r1
                (20, 3, 6, 4),     # pc 3: BRANCH lt -> tgt=6 (live), fall=4 (live, records r0 >= r1)
                (20, 3, 7, 6),     # pc 4: BRANCH lt -> tgt=7 (DEAD: r0 >= r1 && r0 < r1 -> `q 0 1`), fall=6
                (1, 0, 0, 1),      # pc 5: unused
                (1, 0, 42, 1),     # pc 6: r0 = 42
                (18, 0, 1, 1),     # pc 7: RET_CHECK r0 clean & const (dead branch if reached at pc 7 would fail!)
            ])
            self.assertEqual(run(rel_dead, bytes([1, 1, 0, 1]), b"q 0 1\n"), 0)
            # Adversarial negative: reachable branch (`sym#1 == sym#2`) paired with foreign valid Farkas proof -> 10!
            reach_branch = _prog([
                (2, 0, 1, 1),
                (2, 1, 2, 1),
                (10, 0, 1, 0),
                (20, 1, 4, 4),
                (1, 0, 1, 1),
                (18, 0, 1, 1),
            ])
            self.assertEqual(run(reach_branch, bytes([1, 0]), good_farkas), 10)

            # 3. Trace leak: branch on kept-out-of-trace symbolic input r0 -> 4 (err=4 trace_leak)!
            leak_branch = _prog([
                (2, 0, 1, 0),      # pc 0: r0 = sym#1 (kept out of trace!)
                (1, 1, 5, 1),      # pc 1: r1 = 5 (clean)
                (10, 0, 1, 0),     # pc 2: CMP r0, r1 (flags kept out of trace!)
                (20, 1, 4, 4),     # pc 3: BRANCH -> REFUSED err=4!
                (18, 1, 1, 1),     # pc 4: RET_CHECK
            ])
            self.assertEqual(run(leak_branch, bytes([1, 1])), 4)

            # 4. Well-founded loop with PLACE_JOIN widening: measure r2 drops 10 -> 9 -> 0 (shown)!
            good_loop = _prog([
                (1, 2, 10, 1),     # pc 0: r2 = 10 (measure, clean)
                (1, 3, 1, 1),      # pc 1: r3 = 1
                (21, 0, 2, 3),     # pc 2: PLACE_JOIN(pid=0, dec_reg=r2, next=3)
                (5, 2, 3, 0),      # pc 3: SUB r2, r3 (r2 = 9 < 10!)
                (22, 2, 0, 0),     # pc 4: JMP back to place pc=2
            ])
            self.assertEqual(run(good_loop, b""), 0)

            # 5. Non-decreasing loop back-edge (measure r2 stays 10) -> 7 (err=7 refused)!
            bad_loop = _prog([
                (1, 2, 10, 1),     # pc 0: r2 = 10
                (21, 0, 2, 2),     # pc 1: PLACE_JOIN(pid=0, dec_reg=r2, next=2)
                (22, 1, 0, 0),     # pc 2: JMP back without decreasing r2 -> REFUSED err=7!
            ])
            self.assertEqual(run(bad_loop, b""), 7)

            # 6. Contracted CALL (`op=23`, mirroring `ElfCarolModel.symAfterCall`):
            #    r0=5, r4=10 (callee-saved), CALL(mode=0, ret=8) -> r0=8, r4 still 10; r0+=r4 -> 18!
            good_call = _prog([
                (1, 0, 5, 1),      # pc 0: r0 = 5 (clean arg)
                (1, 4, 10, 1),     # pc 1: r4 = 10 (callee-saved)
                (23, 0, 8, 0),     # pc 2: CALL_CONTRACT(mode=0, ret=8) -> r0=8, r1..r3 clobbered
                (4, 0, 4, 0),      # pc 3: ADD r0, r4 -> r0 = 18 (constant, clean!)
                (18, 0, 1, 1),     # pc 4: RET_CHECK(r0, req_clean=1, req_const=1) -> 0
            ])
            self.assertEqual(run(good_call, b""), 0)

            # 6b. Negative: CALL with non-clean r0 -> REFUSED err=4 (trace leak)!
            leak_call = _prog([
                (2, 0, 1, 0),      # pc 0: r0 kept out of trace (clean=0)
                (23, 0, 8, 0),     # pc 1: CALL -> REFUSED err=4!
                (18, 0, 1, 1),     # pc 2: RET_CHECK
            ])
            self.assertEqual(run(leak_call, b""), 4)

            # 6c. Negative: relying on clobbered caller-saved r1 after CALL -> REFUSED!
            clobber_call = _prog([
                (1, 0, 5, 1),      # pc 0: r0 = 5
                (1, 1, 99, 1),     # pc 1: r1 = 99 (caller-saved!)
                (23, 0, 8, 0),     # pc 2: CALL -> clobbers r1 to non-clean sym!
                (18, 1, 1, 1),     # pc 3: RET_CHECK(r1, clean=1, const=1) -> REFUSED err=4!
            ])
            self.assertEqual(run(clobber_call, b""), 4)

            # 6d. Negative: standalone unlinked CALL (`mode=2` with no callee bound) -> REFUSED err=5!
            unlinked_call = _prog([
                (1, 0, 5, 1),
                (23, 2, 0, 0),
                (18, 0, 1, 1),
            ])
            self.assertEqual(run(unlinked_call, b""), 5)

            # 7. Gap #2: Symbolic `ADD_WRAP(r0, r1)` emits exact 3-term SSA equality `kind = 7` (`v100 == x1 + x2`)
            #    plus propagated upper bound (`v100 <= 148`) when no-wrap is proved from branch bounds!
            #    Program: assume `x1 < 100` (pc 0..3), assume `x2 < 50` (pc 4..5), `r0 += r1` -> `v100 == x1 + x2`,
            #    `CMP_RI(r0, 200)`, `BRANCH ge` (DEAD: `v100 >= 200` refuted by `x1 <= 99` (row 0) + `x2 <= 49` (row 1)
            #    + `x1 + x2 - v100 >= 0` (row 3) + `v100 - 200 >= 0` (row 5) -> `q 0 1 3 5`)!
            add_ssa = _prog([
                (2, 0, 1, 1),      # pc 0: r0 = sym#1 (clean)
                (2, 1, 2, 1),      # pc 1: r1 = sym#2 (clean)
                (24, 0, 100, 0),   # pc 2: CMP_RI r0, 100
                (20, 3, 4, 9),     # pc 3: BRANCH lt (r0 < 100 -> pc 4 live; r0 >= 100 -> pc 9 live)
                (24, 1, 50, 0),    # pc 4: CMP_RI r1, 50
                (20, 3, 6, 9),     # pc 5: BRANCH lt (r1 < 50 -> pc 6 live; r1 >= 50 -> pc 9 live)
                (4, 0, 1, 0),      # pc 6: ADD_WRAP r0, r1 -> v100 == sym#1 + sym#2 (no wrap: 99+49 < 2^32!)
                (24, 0, 200, 0),   # pc 7: CMP_RI r0, 200
                (20, 6, 11, 9),    # pc 8: BRANCH ge -> tgt=11 DEAD (`q 0 1 3 5`), fall=9 live!
                (1, 0, 42, 1),     # pc 9: r0 = 42
                (18, 0, 1, 1),     # pc 10: RET_CHECK r0
                (18, 1, 1, 1),     # pc 11: dead branch (would fail clean-const if reached!)
            ])
            # Branch order (LIFO worklist):
            #   pc 3: (t=1 pc4, f=1 pc9) -> pops pc9 (returns 42), then pops pc4!
            #   pc 5: (t=1 pc6, f=1 pc9) -> pops pc9 (returns 42), then pops pc6!
            #   pc 8: (t=0 DEAD, f=1 pc9) -> `q 0 1 3 5\n` refutes `v100 >= 200`!
            self.assertEqual(run(add_ssa, bytes([1, 1, 1, 1, 0, 1]), b"q 0 1 3 5\n"), 0)
            # Negative: `CMP_RI r0, 100` makes `v100 >= 100` REACHABLE (99 + 49 = 148 >= 100) -> REFUSED (10)!
            add_ssa_bad = _prog([
                (2, 0, 1, 1), (2, 1, 2, 1), (24, 0, 100, 0), (20, 3, 4, 9),
                (24, 1, 50, 0), (20, 3, 6, 9), (4, 0, 1, 0), (24, 0, 100, 0),
                (20, 6, 11, 9), (1, 0, 42, 1), (18, 0, 1, 1), (18, 1, 1, 1),
            ])
            self.assertEqual(run(add_ssa_bad, bytes([1, 1, 1, 1, 0, 1]), b"q 0 1 3 5\n"), 10)

            # 8. Gap #2: `ADD_RI` (`op=25`) + `SUB_RI` (`op=26`) inline offset folding (`r2 = x1 + 5; r2 = r2 - 2` -> `x1 + 3`):
            #    under `x1 < 100` (row 0: 99 - x1 >= 0), `r2 >= 200` folds to `x1 >= 197` (row 1: x1 - 197 >= 0) -> `q 0 1`!
            ri_prog = _prog([
                (2, 0, 1, 1),      # pc 0: r0 = sym#1
                (24, 0, 100, 0),   # pc 1: CMP_RI r0, 100
                (20, 3, 3, 7),     # pc 2: BRANCH lt -> pc 3 (x1 < 100), pc 7
                (25, 2, 0, 5),     # pc 3: ADD_RI r2, r0, 5   (r2 = x1 + 5, lo=5, hi=104)
                (26, 2, 2, 2),     # pc 4: SUB_RI r2, r2, 2   (r2 = x1 + 3, lo=3, hi=102)
                (24, 2, 200, 0),   # pc 5: CMP_RI r2, 200     -> folds to `x1 vs 197`!
                (20, 6, 9, 7),     # pc 6: BRANCH ge -> tgt=9 DEAD (`q 0 1`), fall=7 live!
                (1, 0, 42, 1),     # pc 7: r0 = 42
                (18, 0, 1, 1),     # pc 8: RET
                (18, 1, 1, 1),     # pc 9: dead
            ])
            self.assertEqual(run(ri_prog, bytes([1, 1, 0, 1]), b"q 0 1\n"), 0)


if __name__ == "__main__":
    unittest.main()
