"""End-to-end tests for Carol's proof-carrying ELF64 ET_REL delivery gate.

    ODE_PROOF_CACHE=0 python3 -B examples/gate/test_gate.py

Build `SoundTop`, `odeverify`, and `ode-verify2` first. Covers:
1. Lean kernel dependency-report positive and negative controls
   (`receive.check_dependencies`).
2. Cold dual-verified (`--verifier both`) packing of all three `needs=none`
   components (`elf_gate.ode`, `b3_slice.ode`, `b32_verdict.ode`) for both
   `x86_64` and `arm64`, confirming identical cross-ISA contract IDs and
   byte-for-byte identity with `examples/gate/orders/*.ocl`.
3. Independent Lean 4 receipt (`Gate.lean`, anchored to `Ode.verify_all_sound`)
   plus all 97 negative controls per architecture (194 total across both ISAs:
   all 39 canonical equations of `elf_gate`, all 40 canonical equations of
   `b3_slice`, all 7 canonical equations of `b32_verdict`, entry stack budgets,
   `disjoint`, `hidden` trace-independence clauses, and embedded proofs).
4. Live native Linux x86-64 differential shadow execution (`shadow.run_shadow`)
   linking all three `needs=none` binaries (`elf_gate.o` + `b3_slice.o` +
   `b32_verdict.o`), checking 15 BLAKE3-256 slice lengths from 0 B to 1 MiB,
   3 out-of-bounds controls, 6 real freshly packed cross-ISA ELF64 objects
   (full self-gating on both x86-64 and arm64), and 41 adversarial ELF64 /
   BLAKE3 / base-32 mutation controls.
"""
import os
from pathlib import Path
import platform
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / 'lang'), str(HERE)]
import ode_audit
import receive
import shadow


def _pack_obj(src_path, arch, out_path):
    """Cold-pack one Ode source file with `--verifier both` and return its audit result."""
    res = ode_audit.pack_verified(
        str(src_path), str(out_path), target=arch, verifier='both'
    )
    if res['verdict'] != 'shown':
        raise AssertionError(f'pack {src_path} ({arch}) failed: {res}')
    for v in ('odeverify', 'verify2'):
        if not res['verifiers'][v]['ok']:
            raise AssertionError(f'{v} failed on {src_path} ({arch}): {res}')
    return res


class GateTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._orig_cache = os.environ.get('ODE_PROOF_CACHE')
        os.environ['ODE_PROOF_CACHE'] = '0'
        receive.build()
        cls._tmp = tempfile.TemporaryDirectory()
        tmp = Path(cls._tmp.name)
        cls.elf_x86 = tmp / 'elf_gate_x86.o'
        cls.elf_arm = tmp / 'elf_gate_arm.o'
        cls.b3_x86 = tmp / 'b3_slice_x86.o'
        cls.b3_arm = tmp / 'b3_slice_arm.o'
        cls.b32_x86 = tmp / 'b32_verdict_x86.o'
        cls.b32_arm = tmp / 'b32_verdict_arm.o'
        cls.pack_res = {
            ('elf', 'x86_64'): _pack_obj(HERE / 'elf_gate.ode', 'x86_64', cls.elf_x86),
            ('elf', 'arm64'): _pack_obj(HERE / 'elf_gate.ode', 'arm64', cls.elf_arm),
            ('b3', 'x86_64'): _pack_obj(HERE / 'b3_slice.ode', 'x86_64', cls.b3_x86),
            ('b3', 'arm64'): _pack_obj(HERE / 'b3_slice.ode', 'arm64', cls.b3_arm),
            ('b32', 'x86_64'): _pack_obj(HERE / 'b32_verdict.ode', 'x86_64', cls.b32_x86),
            ('b32', 'arm64'): _pack_obj(HERE / 'b32_verdict.ode', 'arm64', cls.b32_arm),
        }

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()
        if cls._orig_cache is None:
            os.environ.pop('ODE_PROOF_CACHE', None)
        else:
            os.environ['ODE_PROOF_CACHE'] = cls._orig_cache

    def test_dependency_check_controls(self):
        theorems = [
            x.split()[-1]
            for x in (HERE / 'Gate.lean').read_text().splitlines()
            if x.startswith('#print axioms ')
        ]
        good = [f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in theorems]
        receive.check_dependencies(good)
        # Missing one theorem must be refused
        with self.assertRaises(ValueError):
            receive.check_dependencies(good[:-1])
        # Extra non-standard axiom must be refused
        bad = good.copy()
        bad[0] = f"'{theorems[0]}' depends on axioms: [propext, Lean.ofReduceBool]"
        with self.assertRaises(ValueError):
            receive.check_dependencies(bad)

    def test_cross_isa_order_identity(self):
        elf_want = (HERE / 'orders' / f'{receive.ELF_GATE_CID}.ocl').read_bytes()
        b3_want = (HERE / 'orders' / f'{receive.B3_SLICE_CID}.ocl').read_bytes()
        b32_want = (HERE / 'orders' / f'{receive.B32_VERDICT_CID}.ocl').read_bytes()
        for key, cid, want, objs in (
            ('elf', receive.ELF_GATE_CID, elf_want, (('x86_64', self.elf_x86), ('arm64', self.elf_arm))),
            ('b3', receive.B3_SLICE_CID, b3_want, (('x86_64', self.b3_x86), ('arm64', self.b3_arm))),
            ('b32', receive.B32_VERDICT_CID, b32_want, (('x86_64', self.b32_x86), ('arm64', self.b32_arm))),
        ):
            for arch, path in objs:
                res = self.pack_res[(key, arch)]
                self.assertEqual(res['contract_b32'], cid)
                elf = ode_audit.parse_elf64(path.read_bytes())
                self.assertEqual(elf['by_name']['.ode.ocl'][0]['body'], want)

    def test_lean_receipt_and_controls_both_isas(self):
        for arch, elf_o, b3_o, b32_o in (
            ('x86_64', self.elf_x86, self.b3_x86, self.b32_x86),
            ('arm64', self.elf_arm, self.b3_arm, self.b32_arm),
        ):
            with self.subTest(arch=arch):
                with tempfile.TemporaryDirectory() as tmp:
                    _, n_ctrl = receive.receive(arch, elf_o, b3_o, b32_o, Path(tmp), test=True)
                    self.assertEqual(n_ctrl, 97)

    def test_live_shadow_native_x86_64(self):
        if platform.system() != 'Linux' or platform.machine() not in ('x86_64', 'AMD64'):
            self.skipTest('Linux x86-64 native ELF64 shared-library execution only')
        n_real, n_b3, n_oob, n_ctrl = shadow.run_shadow(
            self.elf_x86, self.b3_x86, self.b32_x86,
            [self.elf_x86, self.b3_x86, self.b32_x86, self.elf_arm, self.b3_arm, self.b32_arm],
        )
        self.assertEqual(n_real, 6)
        self.assertEqual(n_b3, 15)
        self.assertEqual(n_oob, 3)
        self.assertEqual(n_ctrl, 41)


if __name__ == '__main__':
    unittest.main(verbosity=2)
